import Lean.Data.Json

/-!
Executable control-flow model of check_frame and _mysql_changes in
code/postsqlfix_lastest/repair/frame.py. A leaf input is the result of
one named AST operation, not an acceptance verdict. For instance, each
row of joinMatches is the _binding_match outcome for one old JOIN
against every candidate JOIN, in source order. The checker below decides
whether that relation has the required ordered subsequence.

The two modes differ at the new FK branch and the final explicit
authorization of structurally acceptable fallback edits. EngineeringFK.lean
tests the corresponding candidate construction on concrete SQL pairs.
-/
set_option autoImplicit false
namespace EngineeringFrameDispatch

structure BlockCheck where
  sameWidth : Bool := true
  changed : List String := []
  joinMatches : List (List Bool) := []
  projectionMatch : Bool := true
  deriving Lean.ToJson

structure Input where
  dialect : String := "mysql"
  allowRestructure : Bool := true
  certifiedLift : Bool := false
  candidateParsed : Bool := true
  originalParsed : Bool := true
  punctuation : Bool := false
  diagnostics : List String := []
  diagnosticOnly : List String := []
  oldSources : List String := []
  newSources : List String := []
  missingTables : List String := []
  sameSelectWidth : Bool := true
  lostWhere : Bool := false
  lostGroup : Bool := false
  prescribed : String := "none" -- none, exact, different
  allEdits : Bool := false
  paddingMatch : Bool := false
  recursiveSlot : Bool := false
  slotMatch : Bool := false
  headerMatch : Bool := false
  sameSetClauses : Bool := true
  selfEquality : Bool := false
  lookupMentioned : Bool := false
  lookupMatches : List Bool := []
  heuristic : Bool := false
  sameRecursiveShape : Bool := true
  tableRebuilt : Bool := false
  tableMatches : Bool := false
  aliasMatch : Bool := false
  bindingMatch : Bool := false
  windowMatch : Bool := false
  fkListed : Bool := false
  fkMatch : Bool := false
  clausePaths : List String := [] -- ok, ambiguous, unmatched
  clauseMatch : Bool := false
  distinctInputs : Bool := true
  sameBlockCount : Bool := true
  sameRootType : Bool := true
  blocks : List BlockCheck := [{}]
  deriving Lean.ToJson

structure Result where
  ids : List String
  reasons : List String
  allow : Bool
  deriving Lean.ToJson

def finish (ids reasons : List String) : Result := ⟨ids,reasons,reasons.isEmpty⟩
def leaf (id : String) (ok : Bool) := finish [id] (if ok then [] else [id])
def issue (test : Bool) (name : String) := if test then [name] else []
def Input.has (x : Input) (name : String) :=
  x.diagnostics.contains name || x.diagnosticOnly.contains name

def bind := ["COLUMN_NOT_FOUND","COLUMN_AMBIGUOUS","TABLE_NOT_IN_FROM","JOIN_SOURCE_NOT_VISIBLE"]
def fk := "COLUMN_NOT_FOUND_NEEDS_JOIN"
def clauses := ["GROUP_BY_INCONSISTENCY","ORDER_BY_REFERENCE"]

/-- Greedy, consuming match. A new JOIN cannot cover two old roles. -/
def joinsFrom : List (List Bool) → Nat → Bool
  | [], _ => true
  | row :: rows, cursor =>
    let suffix := row.drop cursor
    let offset := suffix.idxOf true
    offset < suffix.length && joinsFrom rows (cursor + offset + 1)

def fallbackBlock (types : List String) (b : BlockCheck) : List String := Id.run do
  let mut out := issue (!b.sameWidth) "projection-width"
  for name in ["where","having","distinct","limit","offset","order","group"] do
    if name == "group" && types.contains "GROUP_BY_INCONSISTENCY" then continue
    if name == "order" && types.contains "ORDER_BY_REFERENCE" then continue
    if b.changed.contains name then out := out ++ [name]
  if !joinsFrom b.joinMatches 0 then out := out ++ ["join"]
  if !types.isEmpty && types.all (bind ++ [fk] ++ clauses).contains && !b.projectionMatch then
    out := out ++ ["projection"]
  return out

/-- Once a needs-JOIN diagnostic reaches this branch, an exact authorized
path or a local binding-only edit is necessary. No other error widens it. -/
def fkDispatch (x : Input) : Result :=
  if x.bindingMatch then leaf "fk-local" true
  else if !x.fkListed then leaf "fk-unlisted" false
  else leaf "fk-path" x.fkMatch

private def dispatch (strict : Bool) (x : Input) : Result := Id.run do
  if x.selfEquality then return leaf "self-equality" false
  let types := x.diagnostics
  if types.isEmpty && !x.diagnosticOnly.isEmpty then return leaf "diagnostic-only" false
  if x.lookupMatches.isEmpty && x.lookupMentioned then return leaf "lookup-invalid" false
  if !x.lookupMatches.isEmpty then return leaf "lookup" (x.lookupMatches.any id)
  if x.heuristic then return leaf "heuristic" false
  if !x.sameRecursiveShape then return leaf "recursive-shape" false
  if types.contains "TABLE_NOT_FOUND" then
    if !x.tableRebuilt then return leaf "table-reconstruction" false
    return leaf "table" x.tableMatches
  if !types.isEmpty && types.all (· == "DUPLICATE_ALIAS") then return leaf "alias" x.aliasMatch
  if strict && types.contains fk then return fkDispatch x
  if !types.isEmpty && types.all bind.contains then return leaf "binding" x.bindingMatch
  if types.any clauses.contains && types.all (bind ++ clauses).contains then
    for status in x.clausePaths do
      if status == "ambiguous" then return leaf "clause-ambiguous" false
      if status == "unmatched" then return leaf "clause-unmatched" false
    return leaf "clause" x.clauseMatch
  if x.has "MYSQL_WINDOW_DISTINCT" && !x.distinctInputs then return leaf "window-distinct" false
  if !x.sameBlockCount then return leaf "blocks" false
  if !x.sameRootType then return leaf "root" false
  return finish ["fallback"] (x.blocks.flatMap (fallbackBlock types))

/-- Reaching the end of the structural checks does not itself authorize
an edit. A preexisting violation list is returned unchanged. The branch
with no active diagnostics remains a generic structural check. -/
def authorize (x : Input) (r : Result) : Result :=
  if r.ids ≠ ["fallback"] ∨ r.reasons ≠ [] ∨ x.diagnostics = [] then r
  else if x.diagnostics.any (bind ++ [fk]).contains && x.bindingMatch then
    leaf "fallback-local" true
  else if x.diagnostics.contains "NESTED_AGGREGATE_FUNCTION" && x.windowMatch then
    leaf "fallback-window" true
  else leaf "no-operator" false

def changes (strict : Bool) (x : Input) :=
  let r := dispatch strict x
  if strict then authorize x r else r

/-- Shared structural checks accumulate reasons; they do not immediately
return. Some later failures replace that list, as in check_frame. -/
def initial (x : Input) : List String := Id.run do
  let removed := x.oldSources.filter fun s => !x.newSources.contains s
  let added := x.newSources.any fun s => !x.oldSources.contains s
  let missing := x.has "TABLE_NOT_FOUND" && removed.all x.missingTables.contains
  let padding := x.dialect == "mysql" && x.has "SET_ARITY_MISMATCH"
  let nested := x.allowRestructure && x.has "NESTED_AGGREGATE_FUNCTION"
  let mut out := []
  if !removed.isEmpty && !(x.allowRestructure && (missing || (added && x.dialect != "mysql"))) then
    out := out ++ ["removed"]
  if added && !x.allowRestructure then out := out ++ ["added"]
  if !x.allowRestructure && !padding && !x.sameSelectWidth then out := out ++ ["select-width"]
  if !nested then
    if x.lostWhere then out := out ++ ["where-removed"]
    if x.lostGroup then out := out ++ ["group-removed"]
  return out

private def early (x : Input) : Option Result := Id.run do
  if x.certifiedLift then return some (leaf "lift" true)
  if !x.candidateParsed then return some (leaf "candidate" false)
  if !x.originalParsed then
    if x.dialect == "mysql" then
      return some (leaf "punctuation" (x.punctuation &&
        ["PARSE_ERROR","SYNTAX_ERROR","PARENTHESES_MISMATCH"].any x.has))
    return some (leaf "parse-other" (x.has "PARSE_ERROR"))
  let reasons := initial x
  if x.dialect != "mysql" then return some (finish ["generic"] reasons)
  let padding := x.has "SET_ARITY_MISMATCH"
  if x.prescribed == "exact" then return some (finish ["mysql","prescribed"] reasons)
  if padding && x.paddingMatch then return some (finish ["mysql","padding"] reasons)
  if x.recursiveSlot then
    return some (finish ["mysql","slot"] (reasons ++ issue (!x.slotMatch) "slot"))
  if x.has "CTE_COLUMN_ALIAS_MISMATCH" then
    return some (finish ["mysql","header"] (reasons ++ issue (!x.headerMatch) "header"))
  if padding then return some (finish ["mysql","padding-invalid"] ["padding-invalid"])
  if x.prescribed == "different" && x.allEdits then
    return some (finish ["mysql","prescribed-invalid"] ["prescribed-invalid"])
  return none

def check (strict : Bool) (x : Input) : Result :=
  match early x with
  | some r => r
  | none =>
    let sets := issue (!x.sameSetClauses) "set-clauses"
    let terminal := changes strict x
    finish ("mysql" :: terminal.ids) (initial x ++ sets ++ terminal.reasons)

def legacy := check false
def reference := check true

/-! Branch identifiers are stable diagnostic names. The first groups cover
the precedence of short circuits; the generated families exercise mixed
permissions without assuming the input subchecks agree with each other. -/

abbrev Fixture := String × Input
private def parseCases : List Fixture :=
  [("certified",{certifiedLift := true,candidateParsed := false}),
   ("candidate-invalid",{candidateParsed := false,originalParsed := false}),
   ("source-invalid",{originalParsed := false}),
   ("punctuation-unsignalled",{originalParsed := false,punctuation := true}),
   ("syntax-without-edit",{originalParsed := false,diagnostics := ["PARSE_ERROR"]}),
   ("other-valid",{dialect := "sqlite"}),
   ("other-bad",{dialect := "sqlite",originalParsed := false}),
   ("other-parse",{dialect := "sqlite",originalParsed := false,diagnostics := ["PARSE_ERROR"]})] ++
  ["PARSE_ERROR","SYNTAX_ERROR","PARENTHESES_MISMATCH"].map fun k =>
    ("punctuation-" ++ k,{originalParsed := false,punctuation := true,diagnostics := [k]})

private def sourceCases : List Fixture :=
  let changes : Input :=
    {oldSources := ["missing","still"],newSources := ["new","still"],sameSelectWidth := false,
     lostWhere := true,lostGroup := true,allowRestructure := false}
  [("all-outer",changes),
   ("generic-add-remove",{changes with dialect := "postgres"}),
   ("foreign-replace",{changes with dialect := "postgres",allowRestructure := true}),
   ("foreign-delete",{changes with dialect := "postgres",newSources := [],allowRestructure := true}),
   ("nested-no-permission",{changes with diagnostics := ["NESTED_AGGREGATE_FUNCTION"]}),
   ("nested-exempt",{changes with
      oldSources := [],allowRestructure := true,
      diagnostics := ["NESTED_AGGREGATE_FUNCTION"]}),
   ("preflight-before-prescribed",{changes with prescribed := "exact",diagnostics := ["MYSQL_STATISTIC"]}),
   ("preflight-before-padding",{changes with paddingMatch := true,diagnostics := ["SET_ARITY_MISMATCH"]}),
   ("preflight-replaced-padding",{changes with diagnostics := ["SET_ARITY_MISMATCH"]}),
   ("preflight-replaced-prescribed",{changes with
      prescribed := "different",allEdits := true,
      diagnostics := ["MYSQL_STATISTIC"]}),
   ("preflight-header",{changes with diagnostics := ["CTE_COLUMN_ALIAS_MISMATCH"]}),
   ("preflight-slot",{changes with recursiveSlot := true,slotMatch := true}),
   ("missing-permitted",{changes with
      diagnostics := ["TABLE_NOT_FOUND"],missingTables := ["missing"],
      lostWhere := false,lostGroup := false,allowRestructure := true,
      tableRebuilt := true,tableMatches := true}),
   ("missing-unrelated",{changes with
      diagnostics := ["TABLE_NOT_FOUND"],missingTables := ["other"],
      allowRestructure := true,tableRebuilt := true,tableMatches := true})]

private def specialCases : List Fixture :=
  let mixed : Input := {diagnostics := ["SET_ARITY_MISMATCH","CTE_COLUMN_ALIAS_MISMATCH",fk]}
  [("prescribed-first",{mixed with prescribed := "exact",recursiveSlot := true,paddingMatch := true}),
   ("padding-before-slot",{mixed with recursiveSlot := true,paddingMatch := true}),
   ("slot-before-header",{mixed with recursiveSlot := true,slotMatch := true}),
   ("slot-invalid",{mixed with recursiveSlot := true}),
   ("header-before-padding-fail",{mixed with headerMatch := true}),
   ("header-invalid",mixed),
   ("padding-before-prescribed-fail",{diagnostics := ["SET_ARITY_MISMATCH"],allEdits := true,
                                      prescribed := "different"}),
   ("partial-prescribed",{diagnostics := ["MYSQL_STATISTIC","COLUMN_NOT_FOUND"],prescribed := "different"}),
   ("set-plus-self",{sameSetClauses := false,selfEquality := true}),
   ("set-before-lookup",{sameSetClauses := false,lookupMatches := [true],diagnostics := [fk]}),
   ("self-before-lookup",{selfEquality := true,diagnostics := [fk],lookupMatches := [true]}),
   ("self-before-diagnostic",{selfEquality := true,diagnosticOnly := [fk]}),
   ("diagnostics-no-authority",{diagnosticOnly := ["COLUMN_NOT_FOUND"],lookupMatches := [true]}),
   ("malformed-lookup",{diagnostics := [fk],lookupMentioned := true,heuristic := true}),
   ("matched-lookup",{diagnostics := [fk],lookupMatches := [false,true,false],heuristic := true}),
   ("unmatched-lookup",{diagnostics := [fk],lookupMatches := [false,false],bindingMatch := true}),
   ("heuristic-before-shape",{diagnostics := [fk],heuristic := true,sameRecursiveShape := false}),
   ("shape-before-table",{diagnostics := ["TABLE_NOT_FOUND"],sameRecursiveShape := false}),
   ("table-no-witness",{diagnostics := ["TABLE_NOT_FOUND",fk],tableMatches := true}),
   ("table-invalid",{diagnostics := ["TABLE_NOT_FOUND",fk],tableRebuilt := true,fkMatch := true}),
   ("table-before-fk",{diagnostics := ["TABLE_NOT_FOUND",fk],tableRebuilt := true,tableMatches := true}),
   ("alias-ok",{diagnostics := ["DUPLICATE_ALIAS","DUPLICATE_ALIAS"],aliasMatch := true}),
   ("alias-fail",{diagnostics := ["DUPLICATE_ALIAS"],diagnosticOnly := [fk]}),
   ("binding-mixed",{diagnostics := bind,bindingMatch := true}),
   ("binding-invalid",{diagnostics := ["COLUMN_AMBIGUOUS"],diagnosticOnly := [fk]}),
   ("group-ambiguous",{diagnostics := clauses,clausePaths := ["ok","ambiguous","unmatched"]}),
   ("order-unmatched",{diagnostics := ["ORDER_BY_REFERENCE"],clausePaths := ["unmatched","ambiguous"]}),
   ("clause-mixed",{diagnostics := clauses ++ bind,clauseMatch := true,clausePaths := ["ok","ok"]}),
   ("clause-invalid",{diagnostics := clauses,clausePaths := ["ok","ok"]}),
   ("distinct-lost",{diagnostics := ["MYSQL_WINDOW_DISTINCT"],distinctInputs := false}),
   ("distinct-diagnostic",{diagnostics := ["OTHER"],diagnosticOnly := ["MYSQL_WINDOW_DISTINCT"],
                           distinctInputs := false,sameRootType := false}),
   ("distinct-ok",{diagnostics := ["MYSQL_WINDOW_DISTINCT"]}),
   ("lost-block",{sameBlockCount := false,sameRootType := false}),
   ("root-changed",{sameRootType := false})]

private def fallbackCases : List Fixture :=
  let test : BlockCheck := {changed := ["where","having","distinct","limit","offset","group","order"],
                            sameWidth := false,projectionMatch := false}
  [("empty-diagnostics",{}),
   ("fallback-all",{diagnostics := ["OTHER"],blocks := [test]}),
   ("fallback-many",{diagnostics := ["OTHER"],blocks := [test,{},test]}),
   ("group-skip",{diagnostics := ["GROUP_BY_INCONSISTENCY","OTHER"],blocks := [test]}),
   ("order-skip",{diagnostics := ["ORDER_BY_REFERENCE","OTHER"],blocks := [test]}),
   ("ordered-extra",{blocks := [{joinMatches := [[false,true,false],[false,false,true]]}]}),
   ("reused-join",{blocks := [{joinMatches := [[true,false],[true,false]]}]}),
   ("reverse-joins",{blocks := [{joinMatches := [[false,true],[true,false]]}]}),
   ("join-missing",{blocks := [{joinMatches := [[]]}]}),
   ("join-inserted",{blocks := [{joinMatches := []}]}),
   ("projection-fk",{diagnostics := [fk],blocks := [{projectionMatch := false}]}),
   ("mixed-projection-fk",{diagnostics := [fk,"OTHER"],blocks := [{projectionMatch := false}]}),
   ("separate-failures",{diagnostics := [fk],sameSetClauses := false,lostGroup := true,
                         blocks := [{joinMatches := [[false]],projectionMatch := false}]})]

private def fkCases : List Fixture :=
  [[],["COLUMN_NOT_FOUND"],["DUPLICATE_ALIAS"],["NESTED_AGGREGATE_FUNCTION"],
   clauses,["OTHER"]].flatMap fun more =>
    let name := "fk-" ++ String.intercalate "-" more
    let x : Input := {diagnostics := fk :: more}
    [(name ++ "-no-evidence",x),
     (name ++ "-local",{x with bindingMatch := true}),
     (name ++ "-unlisted",{x with fkMatch := true}),
     (name ++ "-wrong",{x with fkListed := true}),
     (name ++ "-allowed",{x with fkListed := true,fkMatch := true}),
     (name ++ "-added-forbidden",{x with
      fkListed := true,fkMatch := true,
      allowRestructure := false,oldSources := ["t"],newSources := ["t","u"]})]

private def authorizationCases : List Fixture :=
  let nested := "NESTED_AGGREGATE_FUNCTION"
  let other : Input := {diagnostics := ["OTHER"]}
  let both : Input := {diagnostics := [nested,"COLUMN_NOT_FOUND"]}
  [("unknown-grant",other),
   ("unknown-binding",{other with bindingMatch := true}),
   ("unknown-window",{other with windowMatch := true}),
   ("both-denied",both),
   ("both-local",{both with bindingMatch := true}),
   ("both-window",{both with windowMatch := true}),
   ("both-prefer-local",{both with bindingMatch := true,windowMatch := true}),
   ("window-only",{diagnostics := [nested],windowMatch := true}),
   ("window-no-match",{diagnostics := [nested]}),
   ("window-diagnostic",{other with diagnosticOnly := [nested],windowMatch := true}),
   ("binding-diagnostic",{other with diagnosticOnly := bind,bindingMatch := true}),
   ("reject-before-authorization",{both with
      bindingMatch := true,windowMatch := true,blocks := [{changed := ["having"]}]}),
   ("join-before-authorization",{both with
      bindingMatch := true,windowMatch := true,blocks := [{joinMatches := [[]]}]}),
   ("outer-failure-plus-local",{both with bindingMatch := true,sameSetClauses := false}),
   ("outer-failure-plus-denial",{both with sameSetClauses := false}),
   ("structural-only",{bindingMatch := true,windowMatch := true})] ++
  bind.map fun k => ("partial-" ++ k,{diagnostics := [k,"OTHER"],bindingMatch := true})

def corpus := parseCases ++ sourceCases ++ specialCases ++ fallbackCases ++ fkCases ++ authorizationCases

def dump : IO Unit := do
  let data := corpus.map fun (label,x) =>
    Lean.Json.mkObj [("label", Lean.toJson label), ("input",Lean.toJson x),
      ("legacy",Lean.toJson (legacy x)), ("reference",Lean.toJson (reference x))]
  IO.println (Lean.toJson data).compress

theorem fk_permission (x : Input) :
    (fkDispatch x).allow = true ↔
      x.bindingMatch = true ∨ (x.fkListed = true ∧ x.fkMatch = true) := by
  cases a : x.bindingMatch <;> cases b : x.fkListed <;> cases c : x.fkMatch <;>
    simp [fkDispatch,a,b,c,leaf,finish]

theorem legacy_fallthrough :
    let x : Input := {diagnostics := [fk], oldSources := ["t"],newSources := ["t","u"]}
    (legacy x).allow = true ∧ (reference x).allow = false := by decide

#guard !joinsFrom [[true],[true]] 0
#guard joinsFrom [[true,false],[false,true]] 0
#guard !(reference {diagnostics := [fk],lookupMentioned := true,bindingMatch := true}).allow
#guard (reference {diagnostics := [fk],bindingMatch := true}).allow
#guard !(reference {diagnostics := [fk],fkListed := true,fkMatch := true,
                    allowRestructure := false,newSources := ["u"]}).allow

/-- Keep every existing specialized branch, recorded failure and
diagnostic-free structural query unchanged outside the FK path. -/
theorem untouched (x : Input) (h : x.diagnostics.contains fk = false)
    (explicit : (changes false x).ids ≠ ["fallback"] ∨
      (changes false x).reasons ≠ [] ∨ x.diagnostics = []) :
    check false x = check true x := by
  have same : dispatch true x = dispatch false x := by simp only [dispatch,h,Bool.and_false]
  have c : changes true x = changes false x := by
    change (dispatch false x).ids ≠ ["fallback"] ∨
      (dispatch false x).reasons ≠ [] ∨ x.diagnostics = [] at explicit
    simp [changes,same,authorize,explicit]
  simp only [check,c]

theorem strictBranch (x : Input)
    (self : x.selfEquality = false)
    (noLookup : x.lookupMentioned = false)
    (none : x.lookupMatches = [])
    (known : x.heuristic = false)
    (shape : x.sameRecursiveShape = true)
    (notTable : x.diagnostics.contains "TABLE_NOT_FOUND" = false)
    (fkGrant : x.diagnostics.contains fk = true) :
    changes true x = fkDispatch x := by
  have active : x.diagnostics.isEmpty = false := by
    cases e : x.diagnostics with
    | nil => simp [e] at fkGrant
    | cons => rfl
  have notAlias : x.diagnostics.all (· == "DUPLICATE_ALIAS") = false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    have := List.all_eq_true.mp ha fk (List.contains_iff_mem.mp fkGrant)
    simp [fk] at this
  have selected : dispatch true x = fkDispatch x := by
    simp only [dispatch,self,active,none,noLookup,known,shape,notTable,notAlias,fkGrant,
      Bool.false_and,Bool.and_false,Bool.true_and,Bool.not_true,Bool.not_false]
    rfl
  cases a : x.bindingMatch <;> cases b : x.fkListed <;>
    simp [changes, selected, authorize, fkDispatch, a, b, leaf, finish]

private theorem true_index (xs : List Bool) (h : xs.idxOf true < xs.length) :
    xs[xs.idxOf true]? = some true := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    cases b with
    | true => simp
    | false =>
      simp [List.idxOf_cons] at h
      simp [List.idxOf_cons, ih h]

/-- Each row corresponds to a distinct prior JOIN. The verifier never
reuses an earlier candidate JOIN, including when equalities repeat. -/
inductive OrderedMatches : List (List Bool) → Nat → Prop
  | nil (cursor) : OrderedMatches [] cursor
  | step {row rest cursor off}
      (hit : (row.drop cursor)[off]? = some true)
      (tail : OrderedMatches rest (cursor + off + 1)) :
      OrderedMatches (row :: rest) cursor

theorem joins_sound (rows : List (List Bool)) (cursor : Nat)
    (ok : joinsFrom rows cursor = true) : OrderedMatches rows cursor := by
  induction rows generalizing cursor with
  | nil => exact .nil _
  | cons row rest ih =>
    simp only [joinsFrom,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply OrderedMatches.step _ (ih _ ok.2)
    exact true_index _ ok.1

theorem fallback_conservative (x : Input) (noFK : x.diagnostics.contains fk = false)
    (pass : (changes true x).reasons = []) : (changes false x).reasons = [] := by
  have same : dispatch true x = dispatch false x := by simp only [dispatch,noFK,Bool.and_false]
  change (dispatch false x).reasons = []
  change (authorize x (dispatch true x)).reasons = [] at pass
  rw [same] at pass
  by_cases empty : (dispatch false x).reasons = []
  · exact empty
  · simp [authorize,empty] at pass

theorem conservative (x : Input) (noFK : x.diagnostics.contains fk = false)
    (accepted : (reference x).allow = true) : (legacy x).allow = true := by

  cases e : early x with
  | some r => simpa only [legacy,reference,check,e] using accepted
  | none =>
    simp only [legacy,reference,check,e,finish,List.isEmpty_iff,List.append_eq_nil_iff] at accepted ⊢
    exact ⟨accepted.1,fallback_conservative x noFK accepted.2⟩

theorem fallback_permission (x : Input) (active : x.diagnostics ≠ []) :
    (authorize x (finish ["fallback"] [])).allow = true ↔
      (x.diagnostics.any (bind ++ [fk]).contains = true ∧ x.bindingMatch = true) ∨
      (x.diagnostics.contains "NESTED_AGGREGATE_FUNCTION" = true ∧ x.windowMatch = true) := by
  simp only [authorize,finish,ne_eq,active,not_true_eq_false,or_false]
  generalize x.diagnostics.any (bind ++ [fk]).contains = a
  generalize x.diagnostics.contains "NESTED_AGGREGATE_FUNCTION" = b
  cases a <;> cases b <;> cases x.bindingMatch <;> cases x.windowMatch <;> decide

theorem unchecked_rejected :
    let x : Input := {diagnostics := ["OTHER"]}
    (legacy x).allow = true ∧ (reference x).allow = false := by decide

#guard (reference {diagnostics := ["OTHER","COLUMN_NOT_FOUND"],bindingMatch := true}).allow
#guard !(reference {diagnostics := ["OTHER"],windowMatch := true}).allow
#guard (reference {diagnostics := ["NESTED_AGGREGATE_FUNCTION"],windowMatch := true}).allow
#guard (reference {}).allow

end EngineeringFrameDispatch
