import IU632Prefix

open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def Matched (w : Fn M) (x : Real M) :=
  ∀ m, ∃ n, m ≤ n ∧ ∀ j, lo (w n) < j → j < lo (w (S n)) →
    bit x j = bool (look (w (S n)) j)

def four (x y z t : Real M) := IU823FO.join (IU823FO.join x y) (IU823FO.join z t)

end InvariantsUniversality.Chapter6.InternalJ
