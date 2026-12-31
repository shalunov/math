import Directed.AffinityTree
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
variable {E H₀ : N M → Real M → Prop} {v L r : N M}
variable {n₁ n₂ n₃ n₄ : Γ → N M}

theorem compare_end (d : Region M D) (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (s : ∀ x, D x → E i x ∧ H₀ i x) (X : Real M)
    (v : ∀ x, D x → α ≤ variation E H₀ i L ω x m) :
    ComparisonAt D E H₀ i L ω α X m := by
  unfold ComparisonAt
  by_cases a : ∃ y, Agree X y m ∧ D y
  · obtain ⟨y,u,b⟩ := a
    rw [variation_move g h _ _ _ u]
    exact products (compare_counts d g h s X m L) (v _ b)
  rw [Reading.zero (P:=D) (fun y t s => a ⟨y,t,s⟩),
    ←MartinLR.Grid.mul_eq 0,times0,←MartinLR.Grid.mul_eq 0,times0]
  exact zle _

theorem compare_root (d : Region M D) (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (s : ∀ x, D x → E i x ∧ H₀ i x) (v : Local L D)
    (y : Local L (E i)) (z : Local L (H₀ i)) (l : m ≤ L) (p : 0 < ω)
    (q : ∀ x, D x → α ≤ variation E H₀ i L ω x m) :
    size D L * size D L * α ≤ size (E i) L * size (H₀ i) L * ev ω := by
  have w (n : N M) : ∀ r X, plus r n = m → ComparisonAt D E H₀ i L ω α X r := by
    apply IU823FO.D.ind (r:=fun n => ∀ r X, plus r n = m → ComparisonAt D E H₀ i L ω α X r) _ _ _ n
    · apply IU823FO.D.allN
      apply allR
      let n := (Num.norm (V.root M)).up.up
      let r := (Num.norm (V.last (base M))).up
      let x := RV.view (V.last (base M).up)
      exact ((r.add n).eq (Num.const _)).imp (comparisonAtD d g h i L ω α x r)
    · intro r X t
      rw [p0] at t
      subst r
      exact compare_end d g h s X q
    intro n ih r X t
    rw [ps,← sp] at t
    have u := ll (leP _ _) (ll (.inl t) l)
    exact compare_branch d g h s v y z u p (fun Z _ => ih _ Z t)
  have u := w m 0 (blank M) (zp _)
  unfold ComparisonAt at u
  rwa [root,root,root,variation_zero g h] at u

def testLevel (ω e : N M) := pow e * pow e * ev ω

theorem test_price (d : Region M D) (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (s : ∀ x, D x → E i x ∧ H₀ i x) (v : Local L D)
    (y : Local L (E i)) (z : Local L (H₀ i)) (l : m ≤ L) (p : 0 < ω)
    (q : ∀ x, D x → testLevel ω e ≤ variation E H₀ i L ω x m) :
    stretch (size D L) e * stretch (size D L) e ≤ size (E i) L * size (H₀ i) L := by
  have w := compare_root d g h s v y z l p q
  have a : 0 < ev ω := tll p (leP _ _)
  rw [←power_left,MartinLR.Grid.mul_eq]
  apply dropR a
  unfold testLevel at w
  apply ll _ w
  exact Or.inl (by grind)

end Predictor

end Directed
