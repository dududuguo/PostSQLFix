import ASTFrame
set_option autoImplicit false
open AbstractAC DialectAcceptance

/-- The generic refinement keeps the rule and adapter obligations explicit.
    The concrete SELECT theorems below discharge both, for every snapshot. -/
def KernelRefinement.All : Prop :=
  ∀ {Q A F R L V : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq F]
    (i : Instance Q A F R L V) (xs : List A) (sql : String),
    RuleLaws i.contract i.checks → AdapterLaws i →
    AC.monitor i.job (services i) xs = some sql → KernelRefinement.Refines i xs sql

structure Guarantees.System {D : Type} (d : SelectSQL.Engine) (ev : Evidence D) : Prop
    extends SelectSQL.Verified d ev where
  general : Structural.All ev
  trees : Structural.AST.AllTrees ev

theorem Guarantees.system {D : Type} (d : SelectSQL.Engine) (ev : Evidence D)
    (base : Guarantees.Dialect ev) : Guarantees.System d ev := by
  have generic : Structural.All ev := by
    intro Q F R L V K _ _ _ _ s rd x b c log hr
    exact Structural.verify s rd x b c ev log Guarantees.kernelProof base hr
  exact ⟨SelectSQL.verify Guarantees.kernelProof d ev base, generic,
    Structural.AST.allTrees ev generic⟩

structure PostSQLFixGuarantees : Prop where
  kernel : Guarantees.Kernel
  schema : Guarantees.Schema
  representation : ∀ sql q, SelectSQL.parse sql = some q ↔ SelectSQL.Spells sql q
  refinement : KernelRefinement.All
  sqlite : Guarantees.System .sqlite DialectAcceptance.sqlite
  mysql : Guarantees.System .mysql DialectAcceptance.mysql

theorem PostSQLFix.guarantees : PostSQLFixGuarantees where
  kernel := Guarantees.kernelProof
  schema := Guarantees.schemaProof
  representation := SelectSQL.parse_iff
  refinement := by
    intro Q A F R L V _ _ _ i xs sql hr ha
    exact KernelRefinement.simulate i xs hr ha (Guarantees.kernelProof.safety _ _)
      (Guarantees.kernelProof.halting _) sql
  sqlite := Guarantees.system .sqlite sqlite <|
    Guarantees.combine Guarantees.kernelProof Guarantees.schemaProof sqlite
    fun e log hr ha => Guarantees.certify Guarantees.kernelProof (attach e sqlite log)
      hr (adapter e sqlite log ha) (sqlite_accept e log hr ha)
  mysql := Guarantees.system .mysql mysql <|
    Guarantees.combine Guarantees.kernelProof Guarantees.schemaProof mysql
    fun e log hr ha => Guarantees.certify Guarantees.kernelProof (attach e mysql log)
      hr (adapter e mysql log ha) (mysql_accept e log hr ha)

#check PostSQLFix.guarantees.representation
#check PostSQLFix.guarantees.refinement
#check PostSQLFix.guarantees.sqlite.general
#check PostSQLFix.guarantees.mysql.general
#check PostSQLFix.guarantees.sqlite.trees
#check PostSQLFix.guarantees.mysql.trees
#check PostSQLFix.guarantees.sqlite.exact
#check PostSQLFix.guarantees.mysql.exact
#check PostSQLFix.guarantees.sqlite.publish
#check PostSQLFix.guarantees.mysql.publish
#print axioms PostSQLFix.guarantees
