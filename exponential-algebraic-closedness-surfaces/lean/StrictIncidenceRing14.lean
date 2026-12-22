module
public import StrictAffineDegree14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}
abbrev AllPlanes (d n : ℕ) := Slope d n ⊕ Fin (d+1)
abbrev IncRing (d : ℕ) (Y : Set (Vec n)) := MvPolynomial (Slope d n) (CoordRing Y)
def incAt (Y : Set (Vec n)) : AllPlanes d n → IncRing d Y :=
  Sum.elim X (fun l=>∑i,X (l,i)*C (variableAt Y i))
def incEval (Y : Set (Vec n)) : MvPolynomial (AllPlanes d n) ℂ →ₐ[ℂ] IncRing d Y :=
  aeval (incAt Y)
def allObserved (g : Slope d n→ℂ) (y : Vec n) : AllPlanes d n→ℂ :=
  Sum.elim g (fun l=> ∑i,g (l,i)*y i)
def keepPos : Kept d n → AllPlanes d n := Sum.map id Fin.succ
def testInc (Y : Set (Vec n)) {y : Vec n} (hy : y∈Y) (W : Slope d n→ℂ) : IncRing d Y →+* ℂ :=
  eval₂Hom (atPoint Y y hy).toRingHom W

theorem testInc_comp (Y : Set (Vec n)) {y : Vec n} (hy : y∈Y) (W : Slope d n→ℂ) :
    (testInc Y hy W).comp (incEval Y).toRingHom=eval (allObserved W y) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [testInc,incEval,MvPolynomial.algebraMap_apply]
  · rintro (i|l)
    · simp [testInc,incEval,incAt,allObserved]
    · simp [testInc,incEval,incAt,allObserved,atPoint_var]

theorem testInc_separate (Y : Set (Vec n)) (T : IncRing d Y)
    (zero : ∀y,∀h:y∈Y,∀W,testInc Y h W T=0) : T=0 := by
  ext m
  change T.coeff m=0
  apply points_separate
  intro y hy
  have over : MvPolynomial.map (atPoint Y y hy).toRingHom T=0 := by
    apply MvPolynomial.funext
    intro W
    rw [(MvPolynomial.eval W).map_zero,←eval₂_eq_eval_map]
    exact zero y hy W
  exact (coeff_map _ T m).symm.trans (by rw [over]; rfl)

theorem incEval_eq_zero (Y : Set (Vec n)) (P : MvPolynomial (AllPlanes d n) ℂ) :
    incEval Y P=0 ↔ ∀y∈Y,∀W,eval (allObserved W y) P=0 := by
  constructor
  · intro eq y hy W
    rw [←testInc_comp Y hy W,RingHom.comp_apply]
    change testInc Y hy W (incEval Y P)=0
    rw [eq,map_zero]
  · intro v
    apply testInc_separate
    intro y hy W
    exact (DFunLike.congr_fun (testInc_comp Y hy W) P).trans (v _ hy _)

theorem keep_independent (Y : Set (Vec n)) (dim : AtLeast Y id d) :
    AlgebraicIndependent ℂ (incAt Y ∘ (keepPos (d:=d) (n:=n))) := by
  apply algebraicIndependent_iff.mpr
  intro P h
  have h' : incEval Y (rename keepPos P)=0 := by unfold incEval; rwa [aeval_rename]
  apply universal_incidence_dominant Y dim
  intro y hy W
  have ev := (incEval_eq_zero _ _).mp h' y hy W
  rw [eval_rename] at ev
  have e : allObserved W y ∘ keepPos=observed W y := by funext i; cases i <;> rfl
  rwa [e] at ev

end EAC.ResultI.Return14
end
