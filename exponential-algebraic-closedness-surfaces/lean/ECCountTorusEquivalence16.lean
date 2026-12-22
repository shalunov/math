module
public import ECCountTrueTorusLift16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows StrictCone.OrdLift16 StrictCone.FlatSlice16
variable {n m k h:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem mon_times (A:Rows k m)(v w:Vec m):monMap A (v*w)=monMap A v*monMap A w:=by
  ext i;change (∏j,(v j*w j)^(A i j))=(∏j,v j^(A i j))*(∏j,w j^(A i j))
  simp only [mul_zpow,Finset.prod_mul_distrib]
theorem extra_blocks {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}(F:ResidualFrame L B):
    B.L*B.baseLift=1 ∧ F.S*B.baseLift=0:=by
  classical
  have ud (a b:Fin n):∑j,B.U a j*B.D j b=(1:Rows n n) a b:=congrFun (congrFun B.left a) b
  constructor
  · ext i j
    change ∑k,B.U (B.enum i).val k*B.D k (B.enum j).val=_
    rw [ud];by_cases ij:i=j
    · subst j;simp
    have ne:(B.enum i).val≠(B.enum j).val:=fun eq=>ij (B.enum.injective (Subtype.ext eq))
    simp [Matrix.one_apply_ne ne,Matrix.one_apply_ne ij]
  · have h:B.remRows*B.baseLift=0:=by
      ext i j;change (∑k,B.U (B.remEnum i).val k*B.D k (B.enum j).val)=0
      rw [ud,Matrix.one_apply_ne];exact fun eq=>(B.remEnum i).property (eq.symm ▸ (B.enum j).property)
    rw [ResidualFrame.S,Matrix.mul_assoc,h,Matrix.mul_zero]
theorem recover_both {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}(F:ResidualFrame L B)
    {u:Vec B.h}{v:Vec (n-B.h)}(ut:Torus u)(vt:Torus v):
    let y:=monMap B.baseLift u*monMap F.R v
    monMap B.L y=u ∧monMap F.S y=v:=by
  dsimp only
  simp only [mon_times,←mon_comp _ _ ut,←mon_comp _ _ vt,(extra_blocks F).1,(extra_blocks F).2,F.blocks.1,F.blocks.2.2,mon_one]
  have zero (a b:ℕ)(x:Vec b):monMap (0:Rows a b) x=1:=by ext j;simp [monMap,chi]
  simp only [zero,mul_one,one_mul,and_self]
/-- No spurious dominant image points in the open residual torus, including
at non-generic additive parameters. -/
theorem actual_residual_equiv {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}(F:ResidualFrame L B)
    (cv:ClosedG V){u:Vec ((n+B.h)+(n-B.h))}(ht:Torus (resH (n:=n) (h:=B.h) (k:=n-B.h) u))(st:Torus (resS (n:=n) (h:=B.h) (k:=n-B.h) u)):
    u∈residualTotal V B.L F.S ↔ ∃p∈V,residualSlot B.L F.S p=u:=by
  constructor
  · intro mem
    refine ⟨resBack B.baseLift F.R u,closed_residual_lift V cv _ _ _ _ F.blocks.2.1 mem ht st,?_⟩
    have eq:=recover_both F ht st
    ext i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simp [residualSlot,mixedSlot,resBack,resAdd]
      · simpa only [resH,resS,residualSlot,mixedSlot,resBack,Fin.append_left,Fin.append_right] using congrFun eq.1 j
    · simpa only [resH,resS,residualSlot,resBack,Fin.append_right] using congrFun eq.2 i
  · rintro ⟨p,pv,rfl⟩;intro f pf van;exact van _ ⟨p,pv,rfl⟩
end EAC.ResultI.Phase15
end


