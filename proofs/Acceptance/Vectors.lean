import Adapter
open Adapter
namespace Vectors
open Receipt

def view : View := ⟨"a","a","b","b","a",1,1,⟨1,2,1,some 4⟩,.sql,true,true⟩
def result : Result → String
  | .rows => "rows" | .empty => "empty" | .sql => "sql" | .infra => "infra" | .malformed => "malformed"

def fmt (p : Path) := String.intercalate "/" (p.map fun (name,i) =>
  name ++ match i with | some n => toString n | none => "")
def nested (d : Nat) : Path :=
  (List.replicate d [("where",none),("this",none),("this",none)]).flatten

def nestedVectors : IO Unit := do
  let names := ["x","X","y","z"]
  for fold in [false,true] do
    let norm := fun (s : String) => if fold then s.toLower else s
    for a in names do
      for b in names do
        for c in names do
          let frames := [(2,c),(1,b),(0,a)].map fun (i,x) =>
            (Frame.mk ⟨nested i,[(norm x,.base "t")]⟩ [norm x],true)
          for x in ["x","X","y","z","absent"] do
            match Bind.key (nested 2) (norm x) "bad" (Scope.collect frames) with
            | .bound r p (.physical t i) col => IO.println s!"nested {fmt r}|{fmt p}|{t}:{i}:{col}"
            | .unresolved r a col => IO.println s!"nested {fmt r}|?|{a}:{col}"
            | _ => throw (IO.userError "unexpected source")
  for path in [[("with",none),("expressions",some 0),("this",none)],
               [("from",none),("this",none),("this",none)]] do
    let f : Frame := ⟨⟨[],[("x",.derived path)]⟩,["x"]⟩
    match Bind.key [] "x" "bad" [f] with
    | .bound _ _ (.exported p i) col => IO.println s!"derived {fmt p}:{i}:{col}"
    | _ => throw (IO.userError "unexpected derived")

def run : IO Unit := do
  for pair in [false,true] do
    for r in [Rows.absent,.zero,.many,.invalid] do
      for e in [Error.none,.empty,.sql,.infra,.invalid] do
        IO.println ("obs " ++ result (normalize pair r e))
  for s in [Result.rows,.empty] do
    let p : Proof := ⟨"b",s⟩
    for status in [Result.rows,.empty,.sql] do
      for missing in [false,true] do
        for stale in [false,true] do
          for wrong in [false,true] do
            let current := {view.now with snapshot := if stale then some 5 else some 4}
            let v := {view with now := current, candidate := if wrong then "b " else "b"}
            let out := deliver v {p with status} (if missing then none else Issue view p)
            IO.println ("pub " ++ if out.1 = "a" then "back" else result out.2)
  for comma in [false,true] do
    for a in ["x","y","z"] do
      let xs := Scope.chain ["x"] [⟨comma,"y"⟩,⟨false,"z"⟩]
      IO.println s!"on {decide (a ∈ xs)}"
  for names in [["x","y"],["a","b"]] do
    let entries := names.map fun a => (a,Source.base "t")
    let f : Frame := ⟨⟨[],entries⟩,names⟩
    for name in names ++ ["","missing"] do
      match Identity.raw none (some (Bind.key [] name "bad" [f])) (.function none) with
      | .binding (.bound _ _ (.physical table i) col) => IO.println s!"id {table} {i} {col}"
      | .binding (.unresolved _ a c) => IO.println s!"id ? [{a}] {c}"
      | _ => throw (IO.userError "unexpected variant")
  let a := Key.slot 0
  let b := Key.slot 1
  let c := Key.slot 2
  for active in [[],[a],[a,b],[a,a,b]] do
    for stale in [false,true] do
      for proposed in [[],[a],[b],[c],[a,b],[c,c]] do
        for history in [[],[c]] do
          for old in [[],[(a,a)],[(c,a)]] do
            for staged in [[],[(a,a)],[(c,a)],[(c,b)],[(a,b)],[(a,a),(c,a)],[(c,c)],[(b,a)]] do
              let input : Ledger.Input := ⟨active,if stale then [c] else active,proposed,history,old,staged⟩
              IO.println s!"gate {Ledger.check input}"
  nestedVectors
end Vectors
#eval Vectors.run
