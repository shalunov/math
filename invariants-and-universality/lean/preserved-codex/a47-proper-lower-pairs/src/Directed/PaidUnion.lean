import Directed.PaidTail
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

variable {Q₀ H₀ : N M → Real M → Prop}

def Priced (D E : Real M → Prop) (α β L b : N M) :=
  pow b * (α*size D L) ≤ pow b * (β*size (meet D E) L) + (α+β)*pow L

theorem settle (h : Account α β L b₀ n D E) : Priced D E α β L b₀ := by
  have t : pow (plus b₀ n) = pow n * pow b₀ := by
    rw [←MartinLR.Grid.mul_eq,power_left]
    exact stretch_assoc _ _ _
  unfold Account at h
  rw [t] at h
  unfold Priced
  apply dropL (pow_pos n)
  apply ll _ (ll (leP _ _) (ll h _))
  · exact Or.inl (by grind)
  exact Or.inl (by grind)

theorem priced_later (d : Region M D) (u : Region M E) (x : Local L D) (y : Local L E)
    (t : L ≤ m) (s : Priced D E α β L b₀) : Priced D E α β m b₀ := by
  obtain ⟨j,rfl⟩ := apart t
  have e : pow (plus L j) = pow j * pow L := by
    rw [←MartinLR.Grid.mul_eq,power_left]
    exact stretch_assoc _ _ _
  unfold Priced at *
  rw [size_scale d x,size_scale (meetR d u) (meetL x y),e,
    ←power_left,←power_left,MartinLR.Grid.mul_eq,MartinLR.Grid.mul_eq]
  apply ll _ (ll (mul_lle (pow j) s) _)
  · exact Or.inl (by grind)
  exact Or.inl (by grind)

/-- Approximate a model-countable union of disjoint events by one
clopen with the same conditional lower bound up to dyadic slack.
Only the approximating clopens at individual levels may overlap. -/
theorem paid_union (ad : AD M) (q : ChoiceDef M Q₀) (v : Disjoint Q₀)
    (d : Region M D) (g : Inside f) (r : ∀ i, Local (f i) D)
    (y : ∀ i, Region M (H₀ i)) (z : ∀ i, Local (f i) (H₀ i))
    (a : ∀ i, approx (Q₀ i) (H₀ i) (plus (S (S b₀)) i))
    (u : ∀ i, Paid (H₀ i) D α β (f i)) :
    ∃ (E : Real M → Prop) (L : N M), Region M E ∧ Local L E ∧ Local L D ∧
      approx (discarded Q₀) E b₀ ∧ Priced E D α β L b₀ := by
  obtain ⟨n,m,T,e,h⟩ := approx_pieces ad q v b₀
  obtain ⟨K,t⟩ := finite_bound g (S n)
  let L := plus K m
  have l (i) (p : i ≤ n) : f i ≤ L := ll (t i (ltS.mpr p)) (leP _ _)
  have c : Local L D := (r n).upward (l n (refl _))
  have w (i) : Local L (assigned m T i) := (assignedL m T i).upward (leQ _ _)
  refine ⟨_,L,chooseR (gatherD (assignedD m T)) n,gather_local w n,c,e,settle (n:=n) ?_⟩
  apply accounts (assignedD m T) w (assigned_disjoint m T) d c
  intro i b
  have p := l i (le_of_lt b)
  have s := (h i b).symm
  rw [sp] at s
  have j := a i
  rw [sp] at j
  exact paid_error (chooseR (assignedD m T) i) (y i) d (w i) ((z i).upward p) c
    (s.next j) (paid_later (y i) d (z i) (r i) p (u i))

end Predictor

end Directed
