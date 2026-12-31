import Directed.VariationPath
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

def ComparisonAt (D : Real M → Prop) (E H₀ : N M → Real M → Prop) (i L ω α : N M)
    (x : Real M) (m : N M) :=
  amt D x m L * amt D x m L * α ≤
    amt (E i) x m L * amt (H₀ i) x m L * variation E H₀ i L ω x m

theorem chooseR (g : ChoiceDef M E) (i : N M) : Region M (E i) := fun x => g (Num.const i) x

theorem comparisonAtD (d : Region M D) (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (i L ω α : N M) (u : RV A x) (w : Num A p) :
    IU823FO.D A (fun z => ComparisonAt D E H₀ i L ω α (x z) (p z)) :=
  let a := amtD d u w (Num.const L)
  (timesD (timesD a a) (Num.const _)).le
    (timesD (timesD (amtD (chooseR g i) u w (Num.const _))
      (amtD (chooseR h i) u w (Num.const _)))
      (variationD g h (Num.const _) (Num.const _) (Num.const _) u w))

theorem compare_counts (d : Region M D) (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (s : ∀ x, D x → E i x ∧ H₀ i x) (X : Real M) (m L : N M) :
    amt D X m L * amt D X m L ≤ amt (E i) X m L * amt (H₀ i) X m L :=
  products (size_mono (blockR d _ _) (blockR (chooseR g i) _ _) _
    (fun x t => ⟨t.1,(s x t.2).1⟩)) (size_mono (blockR d _ _) (blockR (chooseR h i) _ _) _
    (fun x t => ⟨t.1,(s x t.2).2⟩))

theorem compare_branch (d : Region M D) (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (s : ∀ x, D x → E i x ∧ H₀ i x) (v : Local L D)
    (y : Local L (E i)) (z : Local L (H₀ i)) (l : S m ≤ L) (p : 0 < ω)
    (n : ∀ Y, Agree X Y m → ComparisonAt D E H₀ i L ω α Y (S m)) :
    ComparisonAt D E H₀ i L ω α X m := by
  rcases total (amt (E i) X m L * amt (H₀ i) X m L) 0 with t|t
  · have u := ll (compare_counts d g h s X m L) t
    unfold ComparisonAt
    rw [u.resolve_right (lt0 _),←MartinLR.Grid.mul_eq,times0]
    exact zle _
  obtain ⟨Y,a,b⟩ := Exit.bit_split X m 0 (.inl rfl)
  obtain ⟨Z,u,o⟩ := Exit.bit_split X m 1 (.inr rfl)
  have x₀ := n _ a
  have x₁ := n _ u
  unfold ComparisonAt at *
  rw [Reading.split l a u b o d v]
  rw [Reading.split l a u b o (chooseR g i) y,Reading.split l a u b o (chooseR h i) z] at t ⊢
  rw [variation_push g h _ _ _ a] at x₀
  rw [variation_push g h _ _ _ u] at x₁
  unfold gapAt at x₀ x₁
  rw [share_branch _ _ _ a b,share_branch _ _ _ u o,
    share_branch _ _ _ a b,share_branch _ _ _ u o] at x₀ x₁
  exact comparison_fork p t (variation_lower g h _ _ _ _ _) (tick_spec _ _ _ _ _ t).1
    (diff_spec _ _) x₀ x₁

end Predictor

end Directed
