import Directed.CountError
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}

variable {Q₀ : N M → Real M → Prop}

theorem meet_gather (D : Real M → Prop) (t : N M → Real M → Prop) (n : N M) :
    meet (gather t n) D = gather (fun i => meet (t i) D) n := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨i,s,h⟩,e⟩;exact ⟨i,s,h,e⟩
  rintro ⟨i,s,h,e⟩;exact ⟨⟨i,s,h⟩,e⟩

theorem meet_step (q : ChoiceDef M Q₀) (r : ∀ i, Local L (Q₀ i)) (v : Disjoint Q₀)
    (d : Region M D) (w : Local L D) (n : N M) :
    size (meet (gather Q₀ (S n)) D) L =
      size (meet (gather Q₀ n) D) L + size (meet (Q₀ n) D) L := by
  rw [meet_gather,meet_gather]
  exact gather_step (fun i x => (q i x).and (d x)) (fun i => meetL (r i) w)
    (fun _ _ _ a b => v _ _ _ a.1 b.1) n

theorem gatheredD (q : ChoiceDef M Q₀) (L : N M) (a : Num A p) :
    Num A (fun w => size (gather Q₀ (p w)) L) :=
  measureD (P:=fun w => gather Q₀ (p w)) (Num.const L)
    (gatherD q a.up.up (RV.view (V.last _)))

theorem gatheredMeetD (q : ChoiceDef M Q₀) (d : Region M D) (L : N M) (a : Num A p) :
    Num A (fun w => size (meet (gather Q₀ (p w)) D) L) :=
  measureD (P:=fun w => meet (gather Q₀ (p w)) D) (Num.const L)
    ((gatherD q a.up.up (RV.view (V.last _))).and (d (RV.view (V.last _))))

theorem paid_gather (q : ChoiceDef M Q₀) (r : ∀ i, Local L (Q₀ i)) (v : Disjoint Q₀)
    (d : Region M D) (w : Local L D) (u : ∀ i, Paid (Q₀ i) D α β L) (n : N M) :
    Paid (gather Q₀ n) D α β L := by
  apply IU823FO.D.ind (r:=fun n => Paid (gather Q₀ n) D α β L) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (timesD (Num.const _) (gatheredD q _ j)).le
      (timesD (Num.const _) (gatheredMeetD q d _ j))
  · unfold Paid
    rw [gather_zero,←MartinLR.Grid.mul_eq,times_zero];exact zle _
  intro j ih
  unfold Paid
  rw [gather_step q r v,meet_step q r v d w,plus_eq]
  apply ll _ (ll (sum_mono ih (u j)) _)
  · rw [plus_eq]
    exact Or.inl (by grind)
  rw [plus_eq];exact Or.inl (by grind)

end Predictor

end Directed
