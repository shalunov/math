import ChangeLabels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y b a E D : ZFSet.{u}}

include U in
theorem NoBinaryHost.square (h : NoBinaryHost M b a) (am : a ∈ M) (bm : b ∈ M)
    (s : a ⊆ b) (ym : Y ∈ M) (size : EqualSize M Y b)
    (z : ∅ ∈ Y) (o : one ∈ Y) : ¬ UniversalSquare M Y D := by
  intro d
  obtain ⟨C,cm,c,onto⟩ := size
  obtain ⟨V,vm,v,g⟩ := inverse_code U ym bm cm c onto
  have m := bit_table_in U ym d.1 (U.down ym o)
  obtain ⟨X,xm,_,n⟩ := h _ (transported_in U bm ym vm m)
  obtain ⟨f,fm,k,km,l,r,e⟩ := d.binary U ym z o (transported_in U ym bm cm xm)
  apply n
  refine ⟨_,recode_in U bm bm ym cm fm,_,recode_in U am bm ym cm km,
    recode_func c onto l (fun _ t => t),recode_func c onto r s,?_⟩
  intro i _ j _ u w a b
  obtain ⟨_,_,x,t,p,_,xi,xp,pu⟩ := rel_mem.mp a
  obtain ⟨_,_,y,q,r,_,yj,yr,rw⟩ := rel_mem.mp b
  exact (transported_eq c.1 xi yj).symm.trans
    ((e x t y q p r xp yr).trans (transported_eq v (g _ _ pu) (g _ _ rw)).symm)

include U in
theorem NoBinaryHost.real (h : NoBinaryHost M b a) (am : a ∈ M) (bm : b ∈ M)
    (s : a ⊆ b) (hw : omega ∈ M) (size : PowerSize M omega b) : ¬ RealSquare M D := by
  rintro ⟨Y,y,d⟩
  obtain ⟨Z,m,p,k⟩ := size
  have eq : Y = Z := by
    apply ZFSet.ext
    intro x
    rw [y.2]
    exact ⟨fun t => (p x t.1).mpr t.2,fun t => ⟨U.down m t,(p x (U.down m t)).mp t⟩⟩
  have z := U.down hw omega_zero
  have e := (y.2 _).mpr ⟨z,null_sub _⟩
  have o := (y.2 _).mpr ⟨singleton_in U z,fun _ t => (mem_singleton.mp t).symm ▸ omega_zero⟩
  exact h.square U am bm s y.1 (eq.symm ▸ k) e o d

variable {l c t : ZFSet.{u}} (B : Ground M l)

include B in
theorem plain_outcome (v : Levels M l a b c t) (P : Plain M a b c)
    {G : Set P.full.Conditions} (g : Generic P.full G) :
    let N := extension P.full G
    DisplayLow N a b c ∧ NoBinaryHost N b a ∧ ¬ ∃ D, RealSquare N D := by
  have h := plain_arithmetic B v P g
  have u := plain_negative B v P g
  have inc := stock_in_extension P.full g B.axioms.basic
  refine ⟨h,u,?_⟩
  rintro ⟨D,d⟩
  exact u.real (generic_space B.axioms g) (inc v.first.1) (inc v.second.1)
    (fun _ t => v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ t) (inc B.nat) h.2.2.2.1 d

end IU1634.Internal
