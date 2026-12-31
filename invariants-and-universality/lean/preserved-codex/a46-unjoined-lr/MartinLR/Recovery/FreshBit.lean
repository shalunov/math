import MartinLR.Recovery.Marginal
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy (patch patchD patch_bit)

def exchange (k : N M) (z : Real M) :=
  let a := evenPart (evenPart z)
  let b := oddPart (evenPart z)
  let c := evenPart (oddPart z)
  let d := oddPart (oddPart z)
  join (join a (patch k b c)) (join (patch k c b) d)

theorem exchangeD {Z : Γ → Real M} (k : N M) (x : RV A Z) :
    RV A (fun t => exchange k (Z t)) :=
  let b := oddD (evenD x)
  let c := evenD (oddD x)
  ((evenD (evenD x)).join (patchD (Num.const _) b c)).join
    ((patchD (Num.const _) c b).join (oddD (oddD x)))

theorem patch_twice (k : N M) (x y : Real M) :
    patch k (patch k x y) (patch k y x) = x := by
  apply Real.by_bit
  intro i
  rw [patch_bit,patch_bit,patch_bit]
  split <;> rfl

theorem exchange_twice (k : N M) (x : Real M) : exchange k (exchange k x) = x := by
  simp only [exchange,even_join,odd_join,patch_twice,join_parts]

theorem patch_agree (k : N M) (h : Agree x y n) (p : Agree r s n) :
    Agree (patch k x r) (patch k y s) n := by
  intro i l
  rw [patch_bit,patch_bit,h i l,p i l]

theorem exchange_agree (k : N M) (w : Agree x y (ev (ev n))) :
    Agree (exchange k x) (exchange k y) (ev (ev n)) := by
  obtain ⟨u,v⟩ := split_agree w
  obtain ⟨a,b⟩ := split_agree u
  obtain ⟨c,d⟩ := split_agree v
  exact inter_agree (inter_agree a (patch_agree k b c)) (inter_agree (patch_agree k c b) d)

theorem exchange_size (k : N M) (d : Region M P) (l : Local (ev (ev n)) P) :
    size (fun z => P (exchange k z)) (ev (ev n)) ≤ size P (ev (ev n)) := by
  let f := fun w => Cyl (exchange k (sample w)) (ev (ev n))
  have c : Inside f := graph_exists
    (cylD (exchangeD k (sampleD (Num.norm (V.root M)))) (Num.const _))
  have a : Region M (fun z => P (exchange k z)) := fun z => d (exchangeD k z)
  have b : Local (ev (ev n)) (fun z => P (exchange k z)) :=
    fun _ _ e => l _ _ (exchange_agree k e)
  apply (size_card a _).le (size_card d _) c
  · exact fun _ h => ⟨_,rfl,((slice_iff b _).mp h).2⟩
  intro i j u v e
  apply canonical_agree ((slice_iff b _).mp u).1 ((slice_iff b _).mp v).1
  have t : Agree (exchange k (sample i)) (exchange k (sample j)) (ev (ev n)) :=
    agreeCyl (by unfold f at e;rw [e];exact own _ _)
  simpa only [exchange_twice] using exchange_agree k t

theorem exchange_thin (k : N M) (t : Thin P j) : Thin (fun z => P (exchange k z)) j := by
  obtain ⟨U,b,q⟩ := t
  let T := fun n z => stage U j n (exchange k z)
  have a : ChoiceDef M T := fun n z => stageD (RV.const _) (Num.const _) n (exchangeD k z)
  have g : nested T := fun e _ => stage_mono e _
  have l (n) : Local (ev (ev n)) (stage U j n) :=
    fun _ _ h => stageL _ _ _ _ _ (h.mono (ll (leP ..) (leP ..)))
  have y (n) : Local (ev (ev n)) (T n) := fun _ _ h => l n _ _ (exchange_agree k h)
  have w (n) : Thin (T n) j := by
    apply clopen_thin (fun z => a (Num.const _) z) (y n)
    exact ll (stretch_mono j (exchange_size k (stageR _ _ _) (l n)))
      (clopen_price (stageR _ _ _) (l n) ⟨U,b,fun _ p => stage_open _ p⟩)
  exact (union_price a g (fun _ => (y _).overt) w).sub fun _ v => (covered ..).mp (q _ v)
end Triangle
end MartinLR.Recovery
