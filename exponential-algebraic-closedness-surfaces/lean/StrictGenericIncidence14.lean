module
public import StrictCompactIncidence14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}
abbrev Slope (d n : ℕ) := Fin (d+1) × Fin n
abbrev Kept (d n : ℕ) := Slope d n ⊕ Fin d

def moments (g : Slope d n → ℂ) (y : Vec n) : Vec d := fun l=> ∑i,g (l.succ,i)*y i
def observed (g : Slope d n→ℂ) (y : Vec n) : Kept d n→ℂ := Sum.elim g (moments g y)
def slopeSeed (s : Fin d ↪ Fin n) (j : Slope d n) : ℂ :=
  Fin.cases 0 (fun l=>if j.2=s l then 1 else 0) j.1
def slopePath (s : Fin d ↪ Fin n) (J : Slope d n→ℂ) (t : ℂ) (j : Slope d n) :=
  slopeSeed s j + t*(J j-slopeSeed s j)
def symbolicSlope (s : Fin d ↪ Fin n) (J : Slope d n→ℂ) (j : Slope d n) : ParameterPoly d :=
  scalarP (slopeSeed s j)+Polynomial.X*scalarP (J j-slopeSeed s j)
def pullP (s : Fin d ↪ Fin n) (J : Slope d n→ℂ) : MvPolynomial (Kept d n) ℂ →+* ParameterPoly d :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) (Sum.elim (symbolicSlope s J) (fun l=>Polynomial.C (MvPolynomial.X l)))
theorem pullP_eval (s : Fin d ↪ Fin n) (J : Slope d n→ℂ) (z : Vec d) (t : ℂ)
    (P : MvPolynomial (Kept d n) ℂ) : evalPair z t (pullP s J P)=eval (Sum.elim (slopePath s J t) z) P := by
  have hom : (evalPair z t).comp (pullP s J)=eval (Sum.elim (slopePath s J t) z) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [pullP,evalPair]
    · rintro (i|l)
      · simp only [RingHom.comp_apply,pullP,eval₂Hom_X',Sum.elim_inl,eval_X,symbolicSlope,map_add,map_mul,scalarP_eval]
        rw [show evalPair z t Polynomial.X=t from Polynomial.eval₂_X _ _]
        rfl
      · simp [pullP,evalPair]
  exact DFunLike.congr_fun hom P

/-- The universal generic incidence hyperplane tuples above an affine
d-dimensional locus have at least (d+1)n+d independent coordinates:
ALL slopes and d of the d+1 intercepts. This is verified on the actual
point family and does not invoke generic projection or a dimension theorem. -/
theorem universal_incidence_dominant (Y : Set (Vec n)) (dimen : AtLeast Y id d)
    (P : MvPolynomial (Kept d n) ℂ)
    (van : ∀y∈Y,∀g : Slope d n→ℂ,eval (observed g y) P=0) : P=0 := by
  obtain ⟨s,dom⟩:=dimen
  apply MvPolynomial.funext
  intro v
  rw [(MvPolynomial.eval v).map_zero]
  by_contra ne
  let J i := v (Sum.inl i)
  let z l := v (Sum.inr l)
  let Q := pullP s J P
  have one : Sum.elim (slopePath s J 1) z=v := by
    funext i; cases i <;> simp [slopePath,J,z]
  have nz : Q≠0 := by
    intro e
    apply ne
    rw [←one,←pullP_eval,show pullP s J P=Q from rfl,e,map_zero]
  apply no_dominant_paths _ _ Q nz _ dom
  intro y hy
  refine ⟨fun t=>moments (slopePath s J t) y,?_,?_,?_⟩
  · apply Continuous.continuousAt; unfold moments slopePath; fun_prop
  · funext l; simp [moments,slopePath,slopeSeed,ite_mul]
  · intro t; rw [show Q=pullP s J P from rfl,pullP_eval]
    exact van y hy _
end EAC.ResultI.Return14
end
