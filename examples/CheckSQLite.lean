import SQLite.FFI
import SQLiteReceipt

/- Optional native replay against BRonen/sqlite-lean. Only fixed, single
   SELECT fixtures are prepared. The FFI does not expose the unparsed tail. -/
open SQLiteReceipt

private def observe (db : SQLite.FFI.Connection) (sql : String) : IO (List Step) := do
  let .ok stmt ← db.prepare sql | return [.fault]
  if (← stmt.columnsCount) == 0 then return [.fault]
  let mut steps := []
  repeat
    let step ← try
        pure (if ← stmt.step then Step.row else Step.done)
      catch _ => pure Step.fault
    steps := step :: steps
    if step != Step.row then break
  return steps.reverse

def main : IO Unit := do
  let db ← SQLite.FFI.connect ":memory:" (SQLite.FFI.Constants.SQLITE_OPEN_READWRITE |||
    SQLite.FFI.Constants.SQLITE_OPEN_CREATE)
  let cases : List (String × List Step × Bool) := [
    ("SELECT 1 WHERE 0", [.done], true),
    ("SELECT 1 UNION ALL SELECT 2", [.row, .row, .done], true),
    ("SELECT 1/0", [.row, .done], true),
    ("SELECT bad_column", [.fault], false),
    ("SELECT 1 UNION ALL SELECT abs(-9223372036854775808)", [.row, .fault], false)]
  for (sql, expected, ok) in cases do
    let xs ← observe db sql
    unless xs == expected && drained xs == ok do
      throw (IO.userError s!"Unexpected SQLite result for {sql}: {repr xs}")
  IO.println s!"SQLite FFI: {cases.length} traces passed"
