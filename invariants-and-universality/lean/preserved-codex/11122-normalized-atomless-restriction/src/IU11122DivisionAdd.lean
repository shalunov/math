import IU11122DivisionSummands

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- Division by a fixed positive mass preserves the literal Add
relation, including each branch in which a summand is zero. -/
theorem division_add (cm : Cut V.toSets m)
    (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (cu : Cut V.toSets u) (cv : Cut V.toSets v)
    (du : CutDivision V m x u) (dv : CutDivision V m y v) (dw : CutDivision V m z w)
    (add : Add V.toSets x y z) : Add V.toSets u v w := by
  have ux := division_empty_iff cm cx du
  have vy := division_empty_iff cm cy dv
  have wz := division_empty_iff cm cz dw
  rcases add with ⟨ex,ey⟩|⟨ey,ex⟩|⟨nx,ny,nz,rule⟩
  · subst z
    exact .inl ⟨ux.mpr ex,division_unique dv dw⟩
  · subst z
    exact .inr (.inl ⟨vy.mpr ey,division_unique du dw⟩)
  have nu := mt ux.mp nx
  have nv := mt vy.mp ny
  refine .inr (.inr ⟨nu,nv,mt wz.mp nz,?_⟩)
  intro r
  constructor
  · intro mr
    have pr := ((dw _).mp mr).1
    refine ⟨pr,?_⟩
    obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
    obtain ⟨i,j,pi,pj,no,mem⟩ := (division_frac dw pa pd).mp mr
    obtain ⟨l,b,k,e,pb,pe,ml,mk,lt⟩ :=
      (actual_plus_iff cx cy nx ny (times_pos pd pj)).mp ((rule _).mp mem).2
    have pl := frac_pos_left (cx.2.1 _ ml).1
    have pk := frac_pos_left (cy.2.1 _ mk).1
    apply (actual_plus_iff cu cv nu nv pd).mpr
    refine ⟨_,_,_,_,times_pos pb pi,times_pos pe pi,division_lift cx du pl pb pi pj no ml,
      division_lift cy dv pk pe pi pj no mk,?_⟩
    calc
      _ = a*i*(b*e)*i := by ring
      _ < (l*e+k*b)*(d*j)*i := times_lt lt pi
      _ = _ := by ring
  rintro ⟨pr,plus⟩
  obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pr
  obtain ⟨l,b,k,e,pb,pe,ml,mk,lt⟩ := (actual_plus_iff cu cv nu nv pd).mp plus
  have pl := frac_pos_left (cu.2.1 _ ml).1
  have pk := frac_pos_left (cv.2.1 _ mk).1
  obtain ⟨i,j,pi,pj,no,mx,my⟩ := common_multiplier cx cy du dv pl pb pk pe ml mk
  refine (division_frac dw pa pd).mpr ⟨i,j,pi,pj,no,(rule _).mpr
    ⟨positive (times_pos pa pi) (times_pos pd pj),?_⟩⟩
  apply (actual_plus_iff cx cy nx ny (times_pos pd pj)).mpr
  refine ⟨_,_,_,_,times_pos pb pj,times_pos pe pj,mx,my,?_⟩
  calc
    _ = a*(b*e)*(i*j*j) := by ring
    _ < (l*e+k*b)*d*(i*j*j) := times_lt lt (times_pos (times_pos pi pj) pj)
    _ = _ := by ring

/-- The existential product witnesses pass in both directions through
the exact pointwise cut union of the restricted sequence. -/
theorem division_continuous (du : CutDivision V m x u)
    (rows : ∀ n, V.mem n V.omega →
      CutDivision V m (V.app g (V.app f n)) (V.app h (V.app f n)))
    (un : ∀ t, V.mem t x ↔ ∃ n, V.mem n V.omega ∧ V.mem t (V.app g (V.app f n))) :
    ∀ r, V.mem r u ↔ ∃ n, V.mem n V.omega ∧ V.mem r (V.app h (V.app f n)) := by
  intro r
  rw [du r]
  constructor
  · rintro ⟨pr,s,t,ps,no,prod,mem⟩
    obtain ⟨n,mn,mt⟩ := (un t).mp mem
    exact ⟨n,mn,(rows n mn r).mpr ⟨pr,s,t,ps,no,prod,mt⟩⟩
  rintro ⟨n,mn,mr⟩
  obtain ⟨pr,s,t,ps,no,prod,mt⟩ := (rows n mn r).mp mr
  exact ⟨pr,s,t,ps,no,prod,(un t).mpr ⟨n,mn,mt⟩⟩

end
end IU11122
