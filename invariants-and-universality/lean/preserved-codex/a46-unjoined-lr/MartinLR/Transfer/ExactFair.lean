import MartinLR.Transfer.FineSigns

/-! For either actual sign, every clopen cover of the comparisons of
exact output arrays has fair probability at least 1/(4d). The input
array in the two integral graphs is literally the same tape. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

open Charge
variable {d : N M} {E Q : N M → Prop}

def Comparison (h n d : N M) (E : N M → Prop) (R B C : Real M) :=
  Exact h n (up E (count n h) d) R B ∧ Exact h n (down E (count n h) d) R C ∧
  E (pack n B h) ∧ ¬E (pack n C h)

def detects (h n l : N M) (E Q : N M → Prop) (side : Prop) (_ j t : N M) :=
  expand n l h E j → ¬expand n l h E t → Q (if side then j else t)

theorem provesD (n h l : N M) (side : Prop) (e : LocalPred M E) (q : LocalPred M Q) :
    Pred3D (detects h n l E Q side) := by
  have w : LocalPred M (expand n l h E) := eventD (pow n) (pow l) h e
  intro Γ A I J K _ j t
  by_cases a : side
  · simp only [detects,ite_eq_left a]
    exact (w j).imp ((w t).neg.imp (q j))
  simp only [detects,ite_eq_right a]
  exact (w j).imp ((w t).neg.imp (q t))

theorem fair_exact (e : LocalPred M E) (q : LocalPred M Q) (p : 2≤d)
    (lo : count n h≤4*tally E (count n h)) (hi : 2*tally E (count n h)≤count n h)
    (l : N M) (side : Prop)
    (a : ∀ R B C, Comparison h n d E R B C →
      Q (if side then pack (n+l) B h else pack (n+l) C h)) :
    count (n+l) h≤4*d*tally Q (count (n+l) h) := by
  have r : Regular h n (up E (count n h) d) := signed_regular e p (upper e p _)
  have s : Regular h n (down E (count n h) d) := signed_regular e p (lower e p _)
  have z (R B C) (b : Exact h n (up E (count n h) d) R B)
      (c : Exact h n (down E (count n h) d) R C) :
      detects h n l E Q side (pack (n+l) R h) (pack (n+l) B h) (pack (n+l) C h) := by
    unfold detects expand liftEvent
    rw [project,project]
    exact fun t u => a R B C ⟨b,c,t,u⟩
  obtain ⟨k,w⟩ := force_cells r s (provesD n h l side e q) z
  let m := count (n+(l+k)) h
  have b : volume (pow (n+l)*pow k) h=m := by
    rw [←powPlus,show n+l+k=n+(l+k) by grind]; rfl
  simp only [b] at w
  have t := span e lo hi (l+k)
  have v := fair (mul_pos (pow_pos (n+l)) (pow_pos k)) (eventD _ _ _ e)
    (eventD (pow (n+l)) (pow k) h q) b p t.1 t.2
  have c (i j t) (x : i<m) (y : j<m) (u : t<m)
      (v : Fits h (pow (n+l)*pow k) (up (expand n (l+k) h E) m d) i j ∧
        Fits h (pow (n+l)*pow k) (down (expand n (l+k) h E) m d) i t ∧
        expand n (l+k) h E j ∧ ¬expand n (l+k) h E t) :
      expand (n+l) k h Q (if side then j else t) := by
    obtain ⟨a,b,c,d⟩ := v
    unfold m at a b
    rw [plus_expand e p] at a
    rw [minus_expand e p] at b
    have u' := w i j t x y u a b
    change E (reduced n (l+k) h j) at c
    change ¬E (reduced n (l+k) h t) at d
    rw [composition y] at c
    rw [composition u] at d
    have k' := u' c d
    by_cases s : side
    · rw [ite_eq_left s] at k' ⊢
      exact k'
    rw [ite_eq_right s] at k' ⊢
    exact k'
  have f : m≤4*d*tally (expand (n+l) k h Q) m := by
    apply v
    by_cases t : side
    · left
      simp only [ite_eq_left t] at c
      exact c
    right
    simp only [ite_eq_right t] at c
    exact c
  unfold m at f
  rw [←show n+l+k=n+(l+k) by grind,mass_expand _ _ _ q,count_add (n+l),
    show 4*d*(count k h*tally Q (count (n+l) h))=
      count k h*(4*d*tally Q (count (n+l) h)) by grind] at f
  exact dropL (count_pos k h) f

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
