import IU1077RadialDepth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {d e t r : Ray} {o x y z p q : Pt}

theorem ray_triangle (h : base d = base e) (a : Nbr (base (J d)) (base (J e))) :
    Adj d e := by
  obtain ⟨t,hx,hy⟩ := a
  have k : gap (base d) (base t) = gap (base d) (base (J t)) := by
    rw [hx,hy,edge_dist,h,edge_dist]
  obtain ⟨r,hr,b⟩ := (flat_ray k).2
  rw [hx] at hr
  have be := (radial_single d).2 hr
  subst r
  have w := b.child
  rw [JJ] at w
  obtain ⟨_,ss,se⟩ := turn_pts b.turn
  rw [JJ] at ss
  have he := ray_unique (ss.trans h) (se.trans hy)
  rwa [he] at w

def Parent (o x p : Pt) := Nbr x p ∧ gap o p + 1 = gap o x

theorem Parent.clique (a : Parent o x p) (b : Parent o x q) : gap p q ≤ 1 := by
  obtain ⟨⟨d,rfl,rfl⟩,ha⟩ := a
  obtain ⟨⟨e,he,rfl⟩,hb⟩ := b
  rw [← he] at hb
  have h := down_ray hb
  rw [he] at h
  rcases (recAt o (base d)).property.clique (down_ray ha) h with h|h
  · rw [h,zero]; decide
  obtain ⟨_,p,q⟩ := turn_pts h.turn
  exact Nbr.bound ⟨_,p,q⟩

theorem roof (a : Nbr x y) (h : gap o x = gap o y) :
    ∃ p, Parent o x p ∧ Parent o y p := by
  obtain ⟨d,rfl,rfl⟩ := a
  obtain ⟨e,he,k⟩ := (flat_ray h).2
  obtain ⟨s,r⟩ := (accurate _ _).2 _ he
  obtain ⟨_,p,q⟩ := turn_pts k.turn
  exact ⟨_,⟨⟨_,s,rfl⟩,r⟩,⟨Nbr.symm ⟨_,p,q⟩,r.trans h⟩⟩

theorem flat_tip {d : Ray} (h : gap o (base d) = gap o (base (J d))) :
    ∃ t, Adj d t ∧ gap o (base (J t)) + 1 = gap o (base d) := by
  obtain ⟨t,ht,k⟩ := (flat_ray h).2
  exact ⟨t,k.symm,((accurate _ _).2 _ ht).2⟩

/-- At a b vertex the three two-step passages of an embedded
hexagon in the paired link contradict the Heisenberg coordinates. -/
theorem noHexBA {g : E} {f u v w z : Ray}
    (a : Adj (ba g) f) (b : Adj f u) (c : Adj u v)
    (d : Adj v w) (e : Adj w z) (l : Adj z (ba g))
    (h : ba g ≠ u) (k : u ≠ w) (j : f ≠ v) : False := by
  obtain ⟨i,rfl⟩ := from_b a
  obtain ⟨m,rfl⟩ := from_c b
  obtain ⟨s,rfl⟩ := from_b c
  obtain ⟨n,rfl⟩ := from_c d
  obtain ⟨r,rfl⟩ := from_b e
  obtain ⟨_,h₁⟩ := from_b b.symm
  obtain ⟨_,h₂⟩ := from_b d.symm
  obtain ⟨_,h₃⟩ := from_b l.symm
  have hi : i ≠ s := by
    rintro rfl
    exact j (by rw [(b_meet h₁).1] at h₁; exact h₁)
  have ht := two_skew (b_meet h₁).2 (fun eq => h (congrArg ba (inv_mul_eq_one.mp eq)))
    (b_meet h₂).2 (fun eq => k (congrArg ba (inv_mul_eq_one.mp eq))) hi
  rw [mul_assoc,mul_inv_cancel_left] at ht
  by_cases he : n = g
  · rw [he,inv_mul_cancel,map_one] at ht
    exact ht one_ray
  have hv := inv_ray (b_ray (b_meet h₃).2 (fun eq => he (inv_mul_eq_one.mp eq)))
  rw [← map_inv,mul_inv_rev,inv_inv] at hv
  exact ht hv

def AtA (x : Pt) := ∃ g, x = va g

theorem hexA {f u v w z : Ray} (a : Adj t f) (b : Adj f u) (c : Adj u v)
    (d : Adj v w) (e : Adj w z) (l : Adj z t)
    (h : t ≠ u) (k : u ≠ w) (j : f ≠ v) (s : v ≠ z) :
    AtA (base t) := by
  cases t with
  | ab g => exact ⟨g,rfl⟩
  | ba g => exact (noHexBA a b c d e l h k j).elim
  | bb i m =>
    obtain ⟨_,rfl⟩ := from_c a
    exact (noHexBA b c d e l a j s k).elim

theorem noAA (h : AtA x) (e : AtA y) (a : Nbr x y) : False := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨u,rfl⟩ := e
  obtain ⟨d,hd,he⟩ := a
  cases d with
  | ab => cases he
  | ba => cases hd
  | bb => cases hd

end
end IU1077.Cap.Development.Radial
