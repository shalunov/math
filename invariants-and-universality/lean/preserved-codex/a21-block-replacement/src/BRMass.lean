import BRColor
import BRSpan

/-! Charging all equal-label cells to actual preword matches. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {A I J B : Type} {L k n m : ℕ}

namespace Grid
variable (G : Grid k n m)

/-- Fiber accounting for an arbitrary classification of occupied cells. -/
theorem filtered_mass (P : G.Used → Prop) :
    ∑ c : G.Used, (if P c then (G.group c).card else 0) =
      (univ.filter fun i => P (G.cell i)).card := by
  let s := univ.filter (fun i => P (G.cell i))
  have h : ∑ c : G.Used, (s.filter fun i => G.cell i = c).card = s.card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro c _
  by_cases hc : P c
  · rw [ite_eq_left hc]
    congr 1
    ext i
    simp only [s, group, mem_filter, mem_univ, true_and]
    exact ⟨fun he => ⟨he.symm ▸ hc,he⟩, fun he => he.2⟩
  · rw [ite_eq_right hc]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact hc (h₂ ▸ (mem_filter.mp h₁).2)

theorem labelled (x y : List A) (hx : n = x.length) (hy : m = y.length)
    (s : Finset (Fin k)) {f : Fin k → Fin L} (hf : G.Proper s f)
    (he : ∀ i ∈ s, x.get ((G.row i).cast hx) = y.get ((G.col i).cast hy)) :
    s.card ≤ L * best x y := by
  subst n m
  exact G.color_bound hf he

end Grid

variable {X : Bank I B L} {Y : Bank J B L} {xs : List I} {ys : List J}

def layout (hL : 0 < L) (M : Match (X.run xs) (Y.run ys) k) : Grid k xs.length ys.length :=
  ⟨fun i => X.index hL xs (M.left i), fun i => Y.index hL ys (M.right i),
   (X.index_mono hL xs).comp M.left.monotone, (Y.index_mono hL ys).comp M.right.monotone⟩

def same (xs : List I) (ys : List J) (a : I → A) (b : J → A)
    (p : Fin xs.length × Fin ys.length) : Prop := a (xs.get p.1) = b (ys.get p.2)

theorem equal_mass (hL : 0 < L) (M : Match (X.run xs) (Y.run ys) k)
    (a : I → A) (b : J → A) :
    let G := layout hL M
    ∑ c : G.Used, (if same xs ys a b c.val then (G.group c).card else 0) ≤
      L * best (xs.map a) (ys.map b) := by
  intro G
  let P (c : G.Used) := same xs ys a b c.val
  rw [G.filtered_mass P]
  let s := univ.filter (fun i => P (G.cell i))
  obtain ⟨f,hf⟩ := G.coloring hL (X.capacity hL M.left) (Y.capacity hL M.right) s
  apply G.labelled (xs.map a) (ys.map b) (by simp) (by simp) s hf
  intro i hi
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_map]
  exact (mem_filter.mp hi).2

theorem old_spans (hL : 0 < L) (M : Match (X.run xs) (Y.run ys) k)
    (c : (layout hL M).Used) :
    let G := layout hL M
    (∃ o, o + G.width M.left c ≤ (X.word (xs.get c.val.1)).length ∧
      G.slice (X.run xs) M.left c = crop (X.word (xs.get c.val.1)) o (G.width M.left c)) ∧
    (∃ p, p + G.width M.right c ≤ (Y.word (ys.get c.val.2)).length ∧
      G.slice (Y.run ys) M.right c = crop (Y.word (ys.get c.val.2)) p (G.width M.right c)) := by
  intro G
  constructor
  · apply G.slice_old X xs hL
    intro i hi
    exact congrArg (fun z : G.Used => z.val.1) ((G.mem_group i c).mp hi)
  · apply G.slice_old Y ys hL
    intro i hi
    exact congrArg (fun z : G.Used => z.val.2) ((G.mem_group i c).mp hi)
end ToralAbC.Symbolic.Replacement
