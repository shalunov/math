import ChordMaximum1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {a b x y t u : MagnitudeCut s} (o : Curve s)

theorem val_solve (na : a ≠ 0) (v : MagnitudeCut s) : ∃ y, a*y = v := by
  obtain ⟨r,eq⟩ := val_inverse na
  exact ⟨r*v,by rw [← MagnitudeCut.mul_assoc,MagnitudeCut.mul_comm a,eq,MagnitudeCut.one_mul]⟩

theorem chord_choice (na : a ≠ 0) (l : a ≤ x) (h : x ≤ b) :
    ∃ d y, d ≠ 0 ∧ (d = a ∨ d = b) ∧ x*x = d*y ∧ a ≤ y ∧ y ≤ b := by
  rcases val_compare (x*x) (a*b) with k|k
  · obtain ⟨v,e⟩ := val_solve na (x*x)
    refine ⟨a,v,na,.inl rfl,e.symm,val_cancel_mul na ?_,val_cancel_mul na ?_⟩
    · rw [e]
      exact val_mul_both l l
    · rw [e]
      exact k
  have nb := val_notzero (val_trans l h) na
  obtain ⟨v,e⟩ := val_solve nb (x*x)
  refine ⟨b,v,nb,.inr rfl,e.symm,val_cancel_mul nb ?_,val_cancel_mul nb ?_⟩
  · rw [e,MagnitudeCut.mul_comm b a]
    exact k
  · rw [e]
    exact val_mul_both h h

theorem Curve.grow_error (na : a ≠ 0) (hab : a ≤ b) (h : o.error a b t)
    (e : b*u = (a+b)*t) : o.error a b u := by
  obtain ⟨x,l,j,k⟩ := h
  obtain ⟨d,y,nd,pt,h',l',j'⟩ := chord_choice na l j
  refine ⟨y,l',j',val_cancel_mul nd ?_⟩
  have q := o.chord_step hab nd pt h' k
  have bd : d ≤ b := pt.elim (fun v => v.symm ▸ hab) (fun v => v.symm ▸ val_refl _)
  have t' : d*u ≤ (d+x)*t := by
    apply val_cancel_mul (val_notzero hab na)
    have i : b*(d*u) = (d*a+d*b)*t := by
      calc
        _ = d*(b*u) := by grind
        _ = _ := by rw [e]; grind
    rw [i,show b*((d+x)*t) = (b*x+d*b)*t by grind]
    exact val_right t (val_add (val_mul_both bd l) (val_refl _))
  rw [Lean.Grind.Semiring.left_distrib]
  exact val_trans (val_add (val_refl _) t') q

theorem Curve.chord (na : a ≠ 0) (l : a ≤ x) (j : x ≤ b) : o.high a b x ≤ o.low a b x := by
  have hab := val_trans l j
  have nb := val_notzero hab na
  have sum := val_notzero (val_left a b) na
  obtain ⟨z,h,k⟩ := o.max_error a b
  obtain ⟨v,p⟩ := val_solve sum (b*z)
  have zv : z ≤ v := by
    apply k
    intro t bad
    obtain ⟨u,e⟩ := val_solve nb ((a+b)*t)
    have w := val_mul b (h _ (o.grow_error na hab bad e))
    rw [e,← p] at w
    exact val_cancel_mul sum w
  have zero : z = 0 := by
    apply Classical.byContradiction
    intro nz
    have i := val_mul (a+b) zv
    rw [p,Lean.Grind.Semiring.right_distrib,Lean.Grind.Semiring.add_comm] at i
    exact val_increment (b*z) (val_nonvanish na nz) (val_unique i (val_left _ _))
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,n,m⟩ := val_gap bad
  exact n (val_unique (zero ▸ h t ⟨x,l,j,m⟩) (val_zero _))

end IU1796.History
