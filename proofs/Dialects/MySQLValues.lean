import MySQL
open MySQL
def ctx : ECtx := { mode := targetMode }
def runE {α} (m : EM α) : Except Err (α × List Warning) := (m.run ctx).run []
#eval (Dbl.ofRat false 1 10).add (Dbl.ofRat false 2 10) |>.render |> Txt.toString
#eval (Dbl.ofInt 1000000000000000).render |> Txt.toString
#eval (Dbl.ofInt 100000000000000).render |> Txt.toString
#eval (Dbl.ofRat false 15 10).render |> Txt.toString
#eval match runE (divide (.int 3) (.int 5)) with | .ok (v, _) => v.render.toString | .error e => e.msg
#eval match runE (divide (.int 2) (.int 3)) with | .ok (v, _) => v.render.toString | .error e => e.msg
#eval match runE (cmpV (.str txt!"9223372036854775807") (.int 9223372036854775806)) with | .ok (v, w) => s!"{v} {w.length}" | .error e => e.msg
#eval match runE (cmpV (.str txt!"1abc") (.int 1)) with | .ok (v, w) => s!"{v} {repr w}" | .error e => e.msg
#eval match runE (arith .add (.int 9223372036854775807) (.int 1) txt!"(9223372036854775807 + 1)") with | .ok (v, _) => v.render.toString | .error e => e.msg
theorem t1 : ((Dbl.ofRat false 1 10).add (Dbl.ofRat false 2 10)).render = txt!"0.30000000000000004" := by decide +kernel
theorem t2 : (runE (divide (.int 3) (.int 5))).toOption.map (·.1) = some (.dec 6000 4) := by decide +kernel
