import IU1077StraightStack
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Stack
variable {s q : Stack} {d e t r u : Ray} {n : ℕ}

theorem secondary_unique (c : Clique s) (h : Up s d) (ht : extra s d t)
    (hr : extra s d r) : t = r := by
  have he := sole c h (by simpa only [JJ] using ht.1.child)
    (by simpa only [JJ] using hr.1.child) ht.2 hr.2
  exact ht.1.reflect.symm.trans ((congrArg (side (J (J d))) he).trans hr.1.reflect)

theorem child_clique (c : Clique s) (h : Up s d) : Clique (grow s d) := by
  intro t r ht hr
  rcases (parents ..).mp ht with h₁|h₁ <;> rcases (parents ..).mp hr with h₂|h₂
  · exact .inl (h₁.trans h₂.symm)
  · exact .inr (h₁.symm ▸ h₂.1)
  · exact .inr (h₂.symm ▸ h₁.1.symm)
  exact .inl (secondary_unique c h h₁ h₂)

def pairLayer (d e : Ray) (s q : Stack) :=
  layer {t | t = d ∨ t = e} (fun t => if t = d then s else if t = e then q else root)

theorem pair_swap (ne : d ≠ e) (s q : Stack) :
    pairLayer d e s q = pairLayer e d q s := by
  unfold pairLayer
  congr 1
  · ext t; simp only [Set.mem_ofPred_eq,or_comm]
  funext t
  by_cases ht : t = d
  · subst t; simp [ne]
  simp [ht]

theorem pair_eq (c : Clique s) (h : Up s d) (a : Adj d e) (hf : Flat s e) :
    grow s d = pairLayer (J d) (side d e) s (level s e) := by
  have hs : extra s d (side d e) := ⟨a.child,by rwa [a.reflect]⟩
  have hx : ∀ t, extra s d t ↔ t = side d e :=
    fun _ => ⟨fun ht => secondary_unique c h ht hs,by rintro rfl; exact hs⟩
  rw [grow_eq]
  unfold extend pairLayer
  congr 1
  · ext t; simp [hx]
  funext t
  by_cases ht : t = side d e
  · subst t; simp [hx,a.reflect]
  simp [hx,ht]

/-- Inductive validity. Every stored parent is itself valid, and its
upward transition is forced to return to this very record. -/
inductive Sound : Stack → Prop
  | good (s : Stack) : Clique s → (∀ d, Down s d → Sound (prev s d)) →
      (∀ d, Down s d → Up (prev s d) (J d) ∧ grow (prev s d) (J d) = s) → Sound s

theorem init : Sound root := .good _ (fun _ _ h => h.elim)
  (fun _ h => h.elim) (fun _ h => h.elim)
theorem Sound.clique (h : Sound s) : Clique s := by cases h; assumption
theorem Sound.pop (h : Sound s) (hd : Down s d) : Sound (prev s d) := by
  cases h with | good _ _ p _ => exact p _ hd
theorem Sound.back (h : Sound s) (hd : Down s d) :
    Up (prev s d) (J d) ∧ grow (prev s d) (J d) = s := by
  cases h with | good _ _ _ p => exact p _ hd

theorem lower_up (h : Sound s) (hd : Down s d) (a : Adj d e) (he : ¬Down s e) :
    Up (prev s d) (side d e) := by
  obtain ⟨hp,hg⟩ := h.back hd
  rcases hp.neighbor a.child with k|k
  · have hw := (secondary _ a.child).mpr k
    rw [hg,a.reflect] at hw
    exact (he hw).elim
  exact k

theorem level_return (h : Sound s) (hd : Down s d) (a : Adj d e) (he : ¬Down s e) :
    Flat (level s e) (J e) ∧ level (level s e) (J e) = s := by
  obtain ⟨hp,hg⟩ := h.back hd
  have hu := lower_up h hd a he
  rw [level_eq h.clique hd a]
  have ha : Adj (J (side d e)) (J e) := by rw [← a.swap]; exact a.symm.child.symm
  have hb := primary (prev s d) (side d e)
  have hc := child_clique (h.pop hd).clique hu
  have hs : side (side d e) (J d) = J e := a.other
  constructor
  · refine ⟨?_,_,hb,ha⟩
    rw [← hs,secondary _ a.child.symm]
    exact fun h' => hp.2 h'.2
  rw [level_eq hc hb ha,fetch,← hs,a.child.symm.reflect,hg]

end Straight

end
end IU1077.Cap.Development
