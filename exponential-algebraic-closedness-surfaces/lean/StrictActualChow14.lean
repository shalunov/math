module
public import StrictSupportDimension14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n q m : ℕ}
def scalarP (c : ℂ) : ParameterPoly q := Polynomial.C (MvPolynomial.C c)
def planeP (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) (l : Fin q) (i : Fin (n+1)) : ParameterPoly q :=
  if i=p then -(Polynomial.C (MvPolynomial.X l : MvPolynomial (Fin q) ℂ) : ParameterPoly q) else
    scalarP (if i=s l then 1 else 0)+Polynomial.X*scalarP (J l i-if i=s l then 1 else 0)
def recordP (v : HExp q (n+1) m) (c : Vec m) (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) : ParameterPoly q :=
  ∑i,scalarP (c i) * ∏b : Fin q × Fin (n+1),(planeP s J p b.1 b.2)^v i b

theorem scalarP_eval (c : ℂ) (z : Vec q) (t : ℂ) : evalPair z t (scalarP c)=c := by simp [scalarP,evalPair]
theorem planeP_eval (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) (l i) (z : Vec q) (t : ℂ) :
    evalPair z t (planeP s J p l i)=varyingPlanes s J p z t l i := by
  by_cases e : i=p
  · simp [planeP,varyingPlanes,e,evalPair]
  · by_cases h : i=s l
    · subst i; simp [planeP,varyingPlanes,e,shade,evalPair,scalarP]
    · simp [planeP,varyingPlanes,e,h,shade,evalPair,scalarP]; ring
theorem recordP_eval (v : HExp q (n+1) m) (c : Vec m) (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1))
    (p : Fin (n+1)) (z : Vec q) (t : ℂ) :
    evalPair z t (recordP v c s J p)=HEval v c (varyingPlanes s J p z t) := by
  simp only [recordP,HEval,map_sum,map_mul,map_prod,map_pow,scalarP_eval,planeP_eval]

/-- A nonzero polynomial in q hyperplane blocks cuts out a canonical
incidence support of dimension < q in EVERY projective chart. This is
not a purity hypothesis and does not assume the existence or continuity
of a family of cycles. -/
theorem chow_dimension (v : HExp q (n+1) m) (c : Vec m) (nonzero : ∃J,HEval v c J≠0) (p : Fin (n+1)) :
    ¬AtLeast (normalizedChart (HSupport v c) p) id q := by
  rintro ⟨s,dom⟩
  obtain ⟨J,ne⟩ := nonzero
  by_cases bad : ∃l,s l=p
  · obtain ⟨l,hl⟩:=bad
    have no := dom (fun w=>w l+(-1)) ((Poly.x l).add (Poly.c (-1))) (fun y hy=>by
      simp [hl,(normalized_support v c p hy).1]) (0:Vec q)
    simpa using no
  · push Not at bad
    let P := recordP v c s J p
    have nz : P≠0 := by
      intro e
      have at1 : varyingPlanes s J p (fun l=>-J l p) 1=J := by
        ext l i
        by_cases a : i=p <;> by_cases b : i=s l <;> simp [varyingPlanes,shade,a,b,bad]
      apply ne
      rw [←at1,← recordP_eval,show recordP v c s J p=P from rfl,e,map_zero]
    apply no_dominant_paths _ _ P nz _ dom
    intro y hy
    obtain ⟨p1,sup⟩:=normalized_support v c p hy
    refine ⟨interceptPath s J p y,?_,funext (path_value s J p y bad),?_⟩
    · unfold interceptPath
      apply continuousAt_pi.mpr; intro l
      apply Continuous.continuousAt
      apply continuous_finsetSum; intro i hi
      by_cases eq : i=p <;> simp only [eq,if_true,if_false] <;> first | exact continuous_const | unfold shade; fun_prop
    · intro t
      rw [show P=recordP v c s J p from rfl,recordP_eval]
      exact sup _ (path_through _ _ _ _ p1 _)

/-- Genuine lower Chow-support convergence. No dimension, flatness,
smoothness, multiplicity, or transverse-intersection input on the
limit. A nonzero limiting record and the defining incidence property
on the actual cycles suffice. -/
theorem actual_lower_chow (v : HExp q (n+1) m) (C : ℕ→Vec m) (s : Vec m)
    (Y : ℕ→Set (Vec (n+1))) (co : Tendsto C atTop (𝓝 s))
    (inc : ∀j,Y j ⊆ HSupport v (C j))
    (hit : ∀j H,HEval v (C j) H=0→∃y∈Y j,‖y‖=1∧Through H y)
    (nonzero : ∃J,HEval v s J≠0)
    (a : Vec n) (inSupport : Fin.cons 1 a∈HSupport v s) :
    ∀ε:ℝ,0<ε→∀ᶠ j in atTop,∃y∈Y j,y 0≠0∧dist (affinePart y) a<ε :=
  lower_chow v C s Y co inc hit nonzero (chow_dimension v s nonzero) a inSupport
end EAC.ResultI.Return14
end
