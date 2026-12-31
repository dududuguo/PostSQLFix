import Bridge.Checker
set_option autoImplicit false
namespace Bridge.Examples

def db : Catalog := [⟨"t",["id","u_id"]⟩, ⟨"u",["id","c"]⟩]
def bad : Ref := ⟨"x","bad"⟩
def peer : Ref := ⟨"y","id"⟩
def good : Ref := ⟨"x","u_id"⟩
def collapsed : Ref := ⟨"y","c"⟩
def gs : Grants := [⟨bad,[],false,false⟩]
def q (r : Ref) : Query :=
  ⟨⟨"t","x"⟩,[⟨⟨"u","y"⟩,"join",[⟨r,peer⟩]⟩],
   [⟨⟨"x","id"⟩,"",""⟩],false,[],[]⟩

/-- Small countermodel to legacy role preservation, expected to remain true. -/
theorem divergence :
    current gs (q bad) (q collapsed) = true ∧
    noExtraLoops (q bad) (q collapsed) = true ∧
    strict db gs (q bad) (q collapsed) = false ∧
    faults db (q collapsed) = [] := by decide

theorem positive :
    strict db gs (q bad) (q good) = true ∧
    (step db gs ⟨q bad,[]⟩ (q good) .model .rows).isSome = true ∧
    step db gs ⟨q bad,[]⟩ (q good) .model .error = none := by decide

#guard !current gs (q bad) (q peer)
#guard !strict db gs (q bad) { q good with distinct := true }
#guard !strict db gs (q bad) { q good with filters := [⟨peer,">","0",false⟩] }
#guard !strict db [] (q bad) (q good)
#guard (step db gs ⟨q bad,[]⟩ (q good) .cached .empty).isSome
#guard !progress [key (q bad) bad,key (q bad) good] [key (q bad) peer] [key (q bad) peer]
#guard !progress [key (q bad) bad,key (q bad) bad] [] [key (q bad) peer]
#print axioms divergence
#print axioms positive
end Bridge.Examples
