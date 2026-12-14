module
public import Steiner.Vieta

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

variable {A B c x y z : ℝ}

theorem same_contact (ha : 1 < A) (hx : UnitOpen x) (hy : UnitOpen y) (hxy : x < y) :
    Q A A (A^2) x y = 0 ↔ 1-y = p A*(1-x) := by
  have h0 : 0 < A := by linarith
  have hp : 0 < A+1 := by linarith
  have h1 : 0 < 2-x-y := by linarith [hx.2, hy.2]
  have h2 := mul_pos h0 (sub_pos.mpr hxy)
  have he : Q A A (A^2) x y = (A*(y-x))^2-(2-x-y)^2 := by unfold Q; ring
  rw [he, sub_eq_zero, sq_eq_sq₀ h2.le h1.le]
  unfold p
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
  constructor <;> intro h <;> linarith only [h]

theorem no_three_same (ha : 1 < A) (h1 : x < y) (h2 : y < z)
    (h : Tri A A A (A^2) (A^2) (A^2) (x,y,z)) : False := by
  rcases h with ⟨hx,hy,hz,hxy,hxz,_⟩
  have he := (same_contact ha hx hy h1).mp hxy
  have hf := (same_contact ha hx hz (h1.trans h2)).mp hxz
  linarith only [he, hf, h2]

def twice (A B c : ℝ) (v : XYZ) : Prop :=
  v.1 < v.2.1 ∧ Tri A A B (A^2) c c v

lemma twice_facts (ha : 1 < A) (h : twice A B c (x,y,z)) :
    1-y = p A*(1-x) ∧ A*(A-1)*(1-x) = D A c z ∧ K A B c z = 0 := by
  rcases h with ⟨hxy,hx,hy,_,h0,h1,h2⟩
  have he := (same_contact ha hx hy hxy).mp h0
  refine ⟨he, (Vieta ha (sub_pos.mpr hx.2)).mp ?_⟩
  rw [← he, sub_sub_cancel, sub_sub_cancel]
  exact ⟨h1,h2⟩

theorem twice_census (ha : 1 < A) (hb : 1 < B) (hg : 0 < A^2*B^2-c^2)
    (hC : ∀ t : ℝ, t < 1 → 0 < C0 A B c t) :
    Census (twice A B c) (gap A B c < 0) := by
  have hA : 0 < A*(A-1) := mul_pos (by linarith) (by linarith)
  constructor
  · constructor
    · rintro ⟨⟨x,y,z⟩,h⟩
      obtain ⟨_, hD, hk⟩ := twice_facts ha h
      apply (root_test ha hb hg h.2.2.2.1 hk).mp
      rw [← hD]
      exact mul_lt_of_lt_one_right hA (sub_lt_self _ h.2.1.1)
    · intro hh
      obtain ⟨z, hz, hk⟩ := K_root hg
      have hd := D_positive ha hg hC hz hk
      have hd' := (root_test ha hb hg hz hk).mpr hh
      let s := D A c z / (A*(A-1))
      have hs : 0 < s := div_pos hd hA
      have hs' : s < 1 := (div_lt_one hA).mpr hd'
      have hl : A*(A-1)*s = D A c z := mul_div_cancel₀ _ hA.ne'
      have hp := mul_pos (p_open ha).1 hs
      have hp' := mul_lt_of_lt_one_left hs (p_open ha).2
      have hx : UnitOpen (1-s) := ⟨by linarith, by linarith⟩
      have hy : UnitOpen (1-p A*s) := ⟨by linarith, by linarith⟩
      have hxy : 1-s < 1-p A*s := by linarith
      refine ⟨⟨1-s,1-p A*s,z⟩,hxy,hx,hy,hz,(same_contact ha hx hy hxy).mpr ?_,
        (Vieta ha hs).mpr ⟨hl,hk⟩⟩
      simp
  · rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h h'
    obtain ⟨hp,hd,hk⟩ := twice_facts ha h
    obtain ⟨hp',hd',hk'⟩ := twice_facts ha h'
    have ez := K_unique hg h.2.2.2.1 hk h'.2.2.2.1 hk'
    change w = z at ez
    subst w
    have he := mul_left_cancel₀ hA.ne' (hd.trans hd'.symm)
    have hu : u = x := by linarith only [he]
    subst u
    have hv : v = y := by linarith only [hp,hp']
    subst v
    rfl

theorem Frame.twice_corners (T : Frame) {i j : I} (ij : i ≠ j) :
    Census (twice (T.A i) (T.A j) (T.c i j)) (T.δ i j < 0) :=
  twice_census (T.A_gt _) (T.A_gt _) (T.gram_pos ij) (fun _ hy => T.vertex_gap ij hy)

end Steiner
