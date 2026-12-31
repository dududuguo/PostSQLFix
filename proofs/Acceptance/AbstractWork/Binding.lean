import AbstractWork.BindSim
set_option autoImplicit false

namespace AbstractWork.Bind
open AbstractAC

theorem targets : FirstBinding.Targets where
  rules := rules
  adapter := adapter
  frame := fun d q a hq ht => frame d q a hq ht
  edit := fun d q a hq ht => edit d q a hq ht
  sameMeaning := sameMeaning
  sameDecision := sameDecision
  firstInstance := firstInstance
  upstream := fun d xs =>
    ⟨fun sql => by rw [← sameDecision]; exact firstInstance d xs sql, output_eq d xs⟩

end AbstractWork.Bind
