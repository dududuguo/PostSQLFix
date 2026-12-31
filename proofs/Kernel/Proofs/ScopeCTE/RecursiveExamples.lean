import ScopeCTE.Recursive
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Recursive.ExamplesProof
open PostSQLFix PostSQLFix.ScopeCTE.Recursive

theorem examples : PostSQLFix.ScopeCTE.Recursive.Examples := by
  unfold Examples
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end PostSQLFix.ScopeCTE.Recursive.ExamplesProof
