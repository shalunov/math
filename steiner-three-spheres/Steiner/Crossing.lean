module
public import Steiner.Arm

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


abbrev XYZ := ℝ × ℝ × ℝ

def Tri (A B C d e f : ℝ) (p : XYZ) : Prop :=
  UnitOpen p.1 ∧ UnitOpen p.2.1 ∧ UnitOpen p.2.2 ∧
  Q A B d p.1 p.2.1 = 0 ∧ Q A C e p.1 p.2.2 = 0 ∧ Q B C f p.2.1 p.2.2 = 0

/-- Classification of a fiber: at most one point, with an exact existence test. -/
structure Census {X : Type} (P : X → Prop) (g : Prop) : Prop where
  exists_iff : (∃ p, P p) ↔ g
  unique : ∀ p q, P p → P q → p = q

variable {A B C d e f x y z : ℝ}

lemma tri_graph (ha : 1 < A) (hb : 1 < B) (hc : 1 < C) (he : e < 1) (hf : f < 1)
    (h : Tri A B C d e f (x,y,z)) :
    0 < z ∧ z < test C ∧ x = arm A C e z ∧ y = arm B C f z ∧ Q A B d x y = 0 := by
  rcases h with ⟨hx, hy, hz, hxy, hxz, hyz⟩
  have hzz := Q_small hc ha he hz.1.le hx.1 hx.2.le ((Q_swap _ _ _ _ _).trans hxz)
  exact ⟨hz.1, hzz, arm_unique ha hc he hz.1.le hzz.le hx.1.le hxz,
    arm_unique hb hc hf hz.1.le hzz.le hy.1.le hyz, hxy⟩

lemma tri_after (ha : 1 < A) (hb : 1 < B) (hc : 1 < C) (he : e < 1) (hf : f < 1)
    {u v w : ℝ} (h : Tri A B C d e f (x,y,z)) (h' : Tri A B C d e f (u,v,w)) :
    ¬ z < w := by
  obtain ⟨hz, hz', rfl, rfl, hh⟩ := tri_graph ha hb hc he hf h
  obtain ⟨hw, hw', rfl, rfl, hh'⟩ := tri_graph ha hb hc he hf h'
  intro hzw
  have ht := rectangle ha hb (arm_open ha hc he hw hw').1 (arm_lt ha hc he hz.le hzw hw'.le)
    (arm_open ha hc he hz hz').2.le (arm_open hb hc hf hw hw').1
    (arm_lt hb hc hf hz.le hzw hw'.le) (arm_open hb hc hf hz hz').2.le hh.le
  exact ht.ne hh'

theorem tri_census (ha : 1 < A) (hb : 1 < B) (hc : 1 < C) (he : e < 1) (hf : f < 1) :
    Census (Tri A B C d e f) (0 < gap A B d ∧ 0 < gap A C e ∧ 0 < gap B C f) := by
  have hp : 0 < (A+1)*(B+1) := by positivity
  constructor
  · constructor
    · rintro ⟨⟨x,y,z⟩, h⟩
      refine ⟨?_, gap_pos ha hc he, gap_pos hb hc hf⟩
      obtain ⟨hz, hz', rfl, rfl, hh⟩ := tri_graph ha hb hc he hf h
      by_contra! hn
      have hn' : Q A B d (test A) (test B) ≤ 0 := by
        rw [Q_test ha hb]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) hp.le
      have hx := arm_open ha hc he hz hz'
      have hy := arm_open hb hc hf hz hz'
      exact (rectangle ha hb hx.1 hx.2 (le_refl _) hy.1 hy.2 (le_refl _) hn').ne hh
    · rintro ⟨hd, _, _⟩
      let H := fun t => Q A B d (arm A C e t) (arm B C f t)
      have ht := test_open hc
      have hh : Continuous H := by
        unfold H Q
        have ha0 := arm_cont A C e
        have hb0 := arm_cont B C f
        fun_prop
      have h0 : 0 < H 0 := by
        unfold H
        rw [(arm_ends ha hc he).1, (arm_ends hb hc hf).1, Q_test ha hb]
        exact div_pos (mul_pos (by norm_num) hd) hp
      have h1 : H (test C) < 0 := by
        unfold H
        rw [(arm_ends ha hc he).2, (arm_ends hb hc hf).2]
        norm_num [Q]
      obtain ⟨t, ⟨ht0, ht1⟩, hroot⟩ := intermediate_value_Icc' ht.1.le hh.continuousOn
        (show (0:ℝ) ∈ Icc (H (test C)) (H 0) from ⟨h1.le, h0.le⟩)
      have htl := lt_of_le_of_ne ht0 (by intro h; rw [← h] at hroot; exact h0.ne' hroot)
      have htr := lt_of_le_of_ne ht1 (by intro h; rw [h] at hroot; exact h1.ne hroot)
      have hx := arm_open ha hc he htl htr
      have hy := arm_open hb hc hf htl htr
      exact ⟨⟨arm A C e t,arm B C f t,t⟩, ⟨hx.1, hx.2.trans (test_open ha).2⟩,
        ⟨hy.1, hy.2.trans (test_open hb).2⟩, ⟨htl, htr.trans ht.2⟩, hroot,
        (arm_info ha hc he ht0 ht1).2, (arm_info hb hc hf ht0 ht1).2⟩
  · rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h h'
    have eq := le_antisymm (not_lt.mp (tri_after ha hb hc he hf h' h))
      (not_lt.mp (tri_after ha hb hc he hf h h'))
    subst w
    obtain ⟨_, _, rfl, rfl, _⟩ := tri_graph ha hb hc he hf h
    obtain ⟨_, _, rfl, rfl, _⟩ := tri_graph ha hb hc he hf h'
    rfl

end Steiner
