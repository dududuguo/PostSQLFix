import Adapter
import AdapterWork.Scope
import AdapterWork.Bind
import AdapterWork.Identity
import AdapterWork.Receipt
import AdapterWork.Ledger
import AdapterWork.Pipeline

namespace Adapter.Solution

theorem all : Adapter.Targets where
  ledger := AdapterWork.Ledger.targets
  pipeline := AdapterWork.Pipeline.targets
  scope := AdapterWork.Scope.targets
  binding := AdapterWork.Bind.targets
  identity := AdapterWork.Identity.targets
  receipt := AdapterWork.Receipt.targets

end Adapter.Solution
