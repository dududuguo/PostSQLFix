import ScopeCTE.Exports
import ScopeCTE.Recursive

namespace PostSQLFix.ScopeCTE
def Targets : Prop := Scope.Targets ∧ Exports.Targets ∧ Recursive.Targets
end PostSQLFix.ScopeCTE
