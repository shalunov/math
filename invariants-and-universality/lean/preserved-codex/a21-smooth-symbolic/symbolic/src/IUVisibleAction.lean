import IUShape

/-! Faithful finite-stage involutions on the actual current alphabet. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Symbolic.Branch

variable {N : ℕ} (w : Word Bits (N+1)) (n : ℕ)

def subgroup : AddSubgroup Vector where
  carrier := Visible w n
  zero_mem' := by intro u h; simp at h
  add_mem' := by
    intro g h hg hh u hu
    rcases Finset.mem_union.mp (Finsupp.support_add hu) with h1|h1
    · exact hg h1
    · exact hh h1
  neg_mem' := by
    intro g hg u hu
    exact hg (by simpa using hu)

abbrev GroupAt := ↥(subgroup w n)

theorem seen_bound : (seen w n).card ≤ N+1 := by
  unfold seen
  refine Finset.card_image_le.trans ?_
  simpa using (Finset.card_le_univ
    (Finset.univ.filter (fun i : Fin (N+1) => w i = true ∧ n+1 ≤ (node i.val).length)))

abbrev Cube (M : ℕ) := Fin (12+M) → ZMod 2

def slot : ↥(seen w n) ↪ Fin (12+N) :=
  Classical.choice (Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin]
    have := seen_bound w n
    omega))

def shift (g : GroupAt w n) : Cube N := by
  classical
  exact fun i => if h : ∃ u, slot w n u = i then g.val h.choose.val else 0

theorem shift_eval (g : GroupAt w n) (u : ↥(seen w n)) :
    shift w n g (slot w n u) = g.val u.val := by
  classical
  have h : ∃ v, slot w n v = slot w n u := ⟨u,rfl⟩
  rw [shift,dite_eq_left h,(slot w n).injective h.choose_spec]

theorem shift_injective : Injective (shift w n) := by
  intro g h he
  apply Subtype.ext
  ext u
  by_cases hu : u ∈ seen w n
  · exact (shift_eval w n g ⟨u,hu⟩).symm.trans
      ((congrFun he _).trans (shift_eval w n h ⟨u,hu⟩))
  · rw [Finsupp.notMem_support_iff.mp (fun h1 => hu (g.property h1)),
        Finsupp.notMem_support_iff.mp (fun h1 => hu (h.property h1))]

instance finiteAt : Finite (GroupAt w n) :=
  Finite.of_injective _ (shift_injective w n)

theorem shift_add (g h : GroupAt w n) :
    shift w n (g+h) = shift w n g + shift w n h := by
  funext i
  simp only [shift,Pi.add_apply]
  split
  · rfl
  · simp

theorem shift_zero : shift w n 0 = 0 := by
  funext i
  simp [shift]

def chart : Fin (Expansion.letters (Rule.shape N)) ≃ Cube N :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Rule.alphabet_size]
    simp [Cube,ZMod.card])

def action (g : GroupAt w n) : Perm (Fin (Expansion.letters (Rule.shape N))) :=
  (chart (N := N)).trans ((Equiv.addLeft (shift w n g)).trans chart.symm)

theorem free (g h : GroupAt w n) (x : Fin (Expansion.letters (Rule.shape N)))
    (he : action w n g x = action w n h x) : g = h := by
  apply shift_injective w n
  exact add_right_cancel (chart.symm.injective he)

theorem act_add (g h : GroupAt w n) :
    action w n (g+h) = (action w n h).trans (action w n g) := by
  apply Equiv.ext
  intro x
  simp [action,shift_add]

theorem act_zero : action w n 0 = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  simp [action,shift_zero]

def odd (g : Vector) : Bool := decide (parity g = 1)

theorem odd_add (g h : Vector) :
    odd (g+h) = (odd g ^^ odd h) := by
  have hp : parity (g+h) = parity g + parity h :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  unfold odd
  rw [hp]
  exact (by decide : ∀ x y : ZMod 2,
    decide (x+y = 1) = (decide (x = 1) ^^ decide (y = 1))) _ _

theorem odd_zero : odd 0 = false := by simp [odd,parity]

def restrict {m : ℕ} (hn : n ≤ m) : GroupAt w m →+ GroupAt w n where
  toFun g := ⟨rho n g.val,visible_rho hn g.property⟩
  map_add' g h := Subtype.ext (rho_add n g.val h.val)
  map_zero' := Subtype.ext (by change rho n 0 = 0; simp [rho])

theorem restrict_odd {m : ℕ} (hn : n ≤ m) (g : GroupAt w m) :
    odd (restrict w n hn g).val = odd g.val := by
  change odd (rho n g.val) = _
  rw [odd,rho_parity];rfl

end ToralAbC.Symbolic.Branch

namespace ToralAbC.Symbolic.Branch
variable {N : ℕ}

def flip (x : Cube N) := decide ((∑ i, x i) = 1)
def push (x : Cube N) : Perm (Fin (Expansion.letters (Rule.shape N))) :=
  (chart (N := N)).trans ((Equiv.addLeft x).trans chart.symm)

theorem push_inj : Injective (push (N := N)) := by
  intro x y he
  exact add_right_cancel (chart.symm.injective (DFunLike.congr_fun he
    (chart.symm (0 : Cube N))))

theorem push_add (x y : Cube N) : push (x+y) = (push y).trans (push x) := by
  apply Equiv.ext
  intro a
  simp [push]

theorem flip_add (x y : Cube N) : flip (x+y) = (flip x ^^ flip y) := by
  simp only [flip,Pi.add_apply,Finset.sum_add_distrib]
  exact (by decide : ∀ x y : ZMod 2,
    decide (x+y = 1) = (decide (x = 1) ^^ decide (y = 1))) _ _

theorem flip_shift (w : Word Bits (N+1)) (n : ℕ) (g : GroupAt w n) :
    flip (shift w n g) = odd g.val := by
  classical
  have hh : ∑ i, shift w n g i = parity g.val := by
    let E := Finset.univ.image (slot w n)
    rw [← Finset.sum_subset (Finset.subset_univ E) (by
      intro i _ hi
      have hn : ¬ ∃ u, slot w n u = i :=
        fun ⟨u,h⟩ => hi (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h⟩)
      rw [shift,dite_eq_right hn])]
    unfold E parity
    rw [Finset.sum_image (slot w n).injective.injOn,
      Finsupp.sum_of_support_subset _ (show g.val.support ⊆ seen w n from g.property)
        _ (fun _ _ => rfl),Finset.sum_subtype (seen w n) (fun _ => Iff.rfl)]
    exact Finset.sum_congr rfl fun u _ => shift_eval w n g u
  rw [flip,hh];rfl

end ToralAbC.Symbolic.Branch
