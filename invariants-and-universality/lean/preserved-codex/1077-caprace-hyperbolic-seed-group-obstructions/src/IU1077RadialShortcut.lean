import IU1077RadialLinks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {o x y z p q r : Pt}

theorem flat_hex {d e f g : Ray} (u : base d = base g)
    (a : Adj d e) (b : Adj e f) (c : Adj f g)
    (hd : gap o (base d) = gap o (base (J d)))
    (hg : gap o (base d) = gap o (base (J g)))
    (he : gap o (base d) + 1 = gap o (base (J e)))
    (hf : gap o (base d) + 1 = gap o (base (J f))) :
    AtA (base d) := by
  obtain ⟨l,al,hl⟩ := flat_tip hd
  obtain ⟨k,ak,hk⟩ := flat_tip ((congrArg (gap o) u.symm).trans hg)
  have sl := (turn_pts al.turn).1
  have sk := (turn_pts ak.turn).1
  have dl := down_ray (d := l) (o := o) (by rwa [← sl])
  have dk := down_ray (d := k) (o := o) (by rw [← sk]; exact hk)
  rw [← sl] at dl
  rw [← sk,← u] at dk
  rw [← u] at hk
  rcases (recAt o (base d)).property.clique dk dl with rfl|j
  · exact (pent a b c ak al.symm).elim
  apply hexA a b c ak j al.symm
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega

theorem roof_change (a : Nbr x y) (i : Parent o x p) (j : Parent o x q)
    (k : Parent o y q) (l : Parent o y r) (hp : p ≠ q) (hr : q ≠ r) :
    AtA q := by
  have h : Nbr q p := unit_edge (le_antisymm (j.clique i)
    (Nat.one_le_iff_ne_zero.mpr (fun e => hp (eq_zero e).symm)))
  have v : Nbr q r := unit_edge (le_antisymm (k.clique l)
    (Nat.one_le_iff_ne_zero.mpr (fun e => hr (eq_zero e))))
  obtain ⟨d,sd,td⟩ := h
  obtain ⟨e,se,te⟩ := j.1.symm
  obtain ⟨f,sf,tf⟩ := k.1.symm
  obtain ⟨g,sg,tg⟩ := v
  rw [← sd]
  have e₁ := i.2
  have e₂ := j.2
  have e₃ := k.2
  have e₄ := l.2
  apply flat_hex (o := o) (sd.trans sg.symm)
  · apply ray_triangle (sd.trans se.symm); rw [td,te]; exact i.1.symm
  · apply ray_triangle (se.trans sf.symm); rw [te,tf]; exact a
  · apply ray_triangle (sf.trans sg.symm); rw [tf,tg]; exact l.1
  · rw [sd,td]; omega
  · rw [sd,tg]; omega
  · rw [sd,te,e₂]
  · rw [sd,tf,e₃]

/-- Descent at the initial endpoint along some shortest path. -/
def Drops (o x y : Pt) := ∃ p, Parent o x p ∧ gap p y + 1 = gap x y

theorem first_lower (a : Parent o x p) (h : gap p y + 1 ≤ gap x y) :
    Drops o x y := ⟨p,a,le_antisymm h (a.1.near y |>.1 |> fun k => by
      rw [sym y x,sym y p] at k; exact k)⟩

/-- On a horizontal four-edge segment some consecutive edges have the
same parent. The path through the parents thus costs at most four. -/
theorem four_shortcut {a b c d e : Pt}
    (ab' : Nbr a b) (bc' : Nbr b c) (cd' : Nbr c d) (de' : Nbr d e)
    (u : gap o a = gap o b) (v : gap o b = gap o c)
    (w : gap o c = gap o d) (s : gap o d = gap o e)
    (h : gap a e = 4) : Drops o a e := by
  obtain ⟨p,ap,bp⟩ := roof ab' u
  obtain ⟨q,bq,cq⟩ := roof bc' v
  obtain ⟨r,cr,dr⟩ := roof cd' w
  obtain ⟨t,dt,et⟩ := roof de' s
  have h₁ := bp.clique bq
  have h₂ := cq.clique cr
  have h₃ := dr.clique dt
  have he : p = q ∨ q = r ∨ r = t := by
    by_contra! hn
    exact noAA (roof_change bc' bp bq cq cr hn.1 hn.2.1)
      (roof_change cd' cq cr dr dt hn.2.1 hn.2.2)
      (unit_edge (le_antisymm h₂ (Nat.one_le_iff_ne_zero.mpr (fun k => hn.2.1 (eq_zero k)))))
  apply first_lower ap
  have := tri p q r
  have := tri p r t
  have := tri p t e
  have := et.1.symm.bound
  rcases he with h'|h'|h'
  · have : gap p q = 0 := by rw [h',zero]
    omega
  · have : gap q r = 0 := by rw [h',zero]
    omega
  · have : gap r t = 0 := by rw [h',zero]
    omega

end
end IU1077.Cap.Development.Radial
