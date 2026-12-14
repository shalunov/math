module

public import Frames
public import Pencil
public import Mathlib.Data.Fin.Rev

/-! Two opposite copies of the additive Hankel matrix group. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace Index
open Module Spectral Finset
variable {F : Type*} [Field F] {t : ℕ}

abbrev Vec (F : Type*) (t : ℕ) := Fin (t+1) → F
abbrev Hnk (F : Type*) (t : ℕ) := Fin (2*t+1) → F

def slot (i j : Fin (t+1)) : Fin (2*t+1) := ⟨i.val+j.val,by omega⟩

def hankel (A : Hnk F t) : Vec F t →ₗ[F] Vec F t where
  toFun x i := ∑ j, A (slot i j) * x j
  map_add' x y := by funext i; simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

lemma hankel_zero (x : Vec F t) : hankel (0 : Hnk F t) x = 0 := by
  funext i
  change (∑ j, (0:F) * x j) = _
  simp

lemma hankel_add (A B : Hnk F t) (x : Vec F t) :
    hankel (A+B) x = hankel A x + hankel B x := by
  funext i
  change (∑ j, (A (slot i j) + B (slot i j)) * x j) =
    (∑ j, A (slot i j) * x j) + ∑ j, B (slot i j) * x j
  simp only [add_mul,Finset.sum_add_distrib]

lemma hankel_neg (A : Hnk F t) (x : Vec F t) :
    hankel (-A) x = -(hankel A x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hankel_add,neg_add_cancel,hankel_zero]

def anti (F : Type*) [Field F] (t : ℕ) : Hnk F t :=
  fun u => if u.val = t then (1:F) else 0

lemma hankel_anti (x : Vec F t) (i : Fin (t+1)) :
    hankel (anti F t) x i = x i.rev := by
  change (∑ j, (if i.val+j.val = t then (1:F) else 0) * x j) = _
  rw [sum_eq_single i.rev]
  · rw [if_pos (by rw [Fin.val_rev];omega),one_mul]
  · intro j _ h
    rw [if_neg (by intro hj;apply h;apply Fin.ext;rw [Fin.val_rev];omega),zero_mul]
  · simp

lemma anti_inv (x : Vec F t) : hankel (anti F t) (hankel (anti F t) x) = x := by
  funext i
  rw [hankel_anti,hankel_anti,Fin.rev_rev]

def powerVec (z : F) (t : ℕ) : Vec F t := fun i => z^i.val

def evalVec (z : F) (t : ℕ) : Vec F t →ₗ[F] F where
  toFun x := ∑ i, z^i.val * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

lemma eval_surj (z : F) (t : ℕ) : Function.Surjective (evalVec z t) := by
  intro a
  refine ⟨fun i => if i = 0 then a else 0, ?_⟩
  change (∑ i : Fin (t+1), z^i.val * (if i = 0 then a else 0)) = a
  simp

lemma spike_rank (z a : F) (x : Vec F t) :
    hankel (spike (2*t+1) z a) x = (a * evalVec z t x) • powerVec z t := by
  funext i
  change (∑ j, a * z^(i.val+j.val) * x j) =
    (a * ∑ j, z^j.val * x j) * z^i.val
  rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl (fun _ _ => by rw [pow_add]; ring)

theorem fixed_plane (z a : F) (t : ℕ) :
    ∃ P : Frame F (Vec F t), P.size = t ∧
      ∀ x ∈ P.X, hankel (spike (2*t+1) z a) x = 0 := by
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl (evalVec z t).ker
  refine ⟨⟨_,_,hY⟩,?_,?_⟩
  · have hs := (evalVec z t).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (eval_surj z t),finrank_top,finrank_self] at hs
    change finrank F (evalVec z t).ker = t
    rw [show finrank F (Vec F t) = t+1 from by simp [Vec]] at hs
    exact Nat.add_left_cancel (hs.trans (Nat.add_comm t 1))
  · intro x hx
    change evalVec z t x = 0 at hx
    rw [spike_rank,hx,mul_zero,zero_smul]

theorem image_line (z a : F) (t : ℕ) :
    ∃ P : Frame F (Vec F t), P.size = t ∧
      ∀ x, hankel (spike (2*t+1) z a) x ∈ P.Y := by
  have hn : powerVec z t ≠ 0 := by
    intro h
    have he := congrFun h 0
    simp [powerVec] at he
  obtain ⟨X,hX⟩ := Submodule.exists_isCompl (Submodule.span F {powerVec z t})
  refine ⟨⟨_,_,hX.symm⟩,?_,?_⟩
  · have hs := Submodule.finrank_add_eq_of_isCompl hX
    rw [finrank_span_singleton hn] at hs
    change finrank F X = t
    rw [show finrank F (Vec F t) = t+1 from by simp [Vec]] at hs
    exact Nat.add_left_cancel (hs.trans (Nat.add_comm t 1))
  · intro x
    rw [spike_rank]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

end Index
