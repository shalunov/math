import IU1077GraphRange
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {d e t : Ray} {x y z o : Pt}

def Accurate (o x : Pt) : Prop :=
  Depth (gap o x) (recAt o x).val ∧
  ∀ d, Down (recAt o x).val d → base d = x ∧ gap o (base (J d)) + 1 = gap o x

theorem Accurate.level_step (h : Accurate o x)
    (b : Flat (recAt o x).val d) : gap o (base (J d)) ≤ gap o x := by
  obtain ⟨e,he,k⟩ := b.2
  obtain ⟨_,p,q⟩ := turn_pts k.turn
  have hn : Nbr (base (J e)) (base (J d)) := ⟨_,p,q⟩
  exact (hn.near o).2.trans (h.2 e he).2.le

theorem Accurate.push (h : Accurate o (base d))
    (a : gap o (base d) + 1 = gap o (base (J d))) :
    Up (recAt o (base d)).val d := by
  rcases split_dir (recAt o (base d)).val d with hd|hf|hu
  · have := (h.2 d hd).2; omega
  · have := h.level_step (d := d) hf; omega
  exact hu

theorem Accurate.extend (h : Accurate o (base d))
    (a : gap o (base d) + 1 = gap o (base (J d))) :
    Accurate o (base (J d)) := by
  have hu := h.push a
  have hr : (recAt o (base (J d))).val = grow (recAt o (base d)).val d := by
    rw [changeRay]; exact hu.step
  rw [Accurate,hr]
  constructor
  · rw [← a]; exact h.1.push (recAt o (base d)).property _ hu
  intro t ht
  rcases (parents ..).mp ht with rfl|⟨k,hf⟩
  · rw [JJ]; exact ⟨rfl,a⟩
  obtain ⟨p,q,r⟩ := turn_pts k.turn
  rw [JJ] at q
  have b := h.level_step hf
  rw [r] at b
  have n : Nbr (base (J d)) (base (J t)) := ⟨t,p.symm,rfl⟩
  have := n.near o
  exact ⟨p.symm,by omega⟩

theorem accurate (o x : Pt) : Accurate o x := by
  induction hn : gap o x generalizing x with
  | zero =>
    obtain rfl := eq_zero hn
    rw [Accurate,based,zero]
    exact ⟨.zero,fun _ h => h.elim⟩
  | succ n ih =>
    obtain ⟨v,a,b⟩ := peel (x := x) (y := o) (by rw [sym,hn]; omega)
    rw [sym v o,sym x o] at b
    obtain ⟨d,rfl,rfl⟩ := a.symm
    exact (ih _ (by omega)).extend b

theorem up_ray (h : gap o (base d) + 1 = gap o (base (J d))) :
    Up (recAt o (base d)).val d := (accurate _ _).push h
theorem down_ray (h : gap o (base (J d)) + 1 = gap o (base d)) :
    Down (recAt o (base d)).val d := by
  have u := up_ray (d := J d) (o := o) (by rwa [JJ])
  have h' := changeRay o (J d)
  rw [JJ] at h'
  rw [h']
  change Down (advance _ _) _
  rw [u.step]
  simpa only [JJ] using primary (recAt o (base (J d))).val (J d)
theorem flat_ray (h : gap o (base d) = gap o (base (J d))) :
    Flat (recAt o (base d)).val d := by
  have ma : Measured (recAt o (base d)) := ⟨_,(accurate o _).1⟩
  have h₁ := altitude (s := recAt o (base d)) (accurate o _).1
  have h₂ := altitude (s := recAt o (base (J d))) (accurate o _).1
  rw [changeRay] at h₂
  rcases Straight.lower ma d (by omega) with hd|hf
  · have := ((accurate o _).2 d hd).2; omega
  exact hf.1

theorem radial_single (d : Ray) :
    Down (recAt (base d) (base (J d))).val (J d) ∧
    Single (recAt (base d) (base (J d))).val (J d) := by
  rw [changeRay,based]
  change Down (advance .root d) (J d) ∧ Single (advance .root d) _
  exact ⟨by rw [(Straight.first d).1.step]; exact primary ..,(Straight.first _).2⟩

theorem edge_dist (d : Ray) : gap (base d) (base (J d)) = 1 := by
  have h := ((accurate _ _).2 _ (radial_single d).1).2
  rw [JJ,zero] at h
  exact h.symm
theorem Nbr.dist (h : Nbr x y) : gap x y = 1 := by
  obtain ⟨d,rfl,rfl⟩ := h; exact edge_dist _
theorem Nbr.ne (h : Nbr x y) : x ≠ y := by
  intro e
  have := h.dist
  rw [e,zero] at this
  contradiction
theorem ray_unique (p : base d = base e) (q : base (J d) = base (J e)) : d = e := by
  have h := (radial_single d).1
  rw [p,q] at h
  exact (show Injective J from Function.Involutive.injective JJ) ((radial_single e).2 h)

end
end IU1077.Cap.Development.Radial
