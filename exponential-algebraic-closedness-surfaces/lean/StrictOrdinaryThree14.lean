module
public import StrictVertical14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone

theorem vertical_value (P : MvPolynomial (Fin 3) ℂ) (u : Vec 2) (t : ℂ) :
    (((finSuccEquiv ℂ 2 P).map (eval u)).eval t) = eval (Fin.cons t u) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    cases i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero,hp]
    | succ j => simp [finSuccEquiv_X_succ,hp]

theorem polynomial_analytic {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Vec n) :
    AnalyticAt ℂ (fun z => eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec n => c) x)
  | add a b ha hb => simpa only [map_add,Pi.add_def] using ha.add hb
  | mul_X p i hp =>
    simpa only [map_mul,eval_X,Pi.mul_def,ContinuousLinearMap.proj_apply] using hp.mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x)

theorem vertical_positive {A : Rows 2 3} {X : Set (Vec 3)}
    (dom : Dominant X (addMap A)) {e : Vec 3 ≃L[ℂ] (Vec 2 × ℂ)}
    (pr : ∀ z, (e z).1 = addMap A z) {P : MvPolynomial (Fin 3) ℂ}
    (hn : P ≠ 0) (zeros : ∀ z, eval (Fin.cons z.2 z.1) P = 0 ↔ e.symm z ∈ X) :
    (finSuccEquiv ℂ 2 P).natDegree ≠ 0 := by
  intro h
  let p := finSuccEquiv ℂ 2 P
  let c := p.coeff 0
  have he : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero h
  have hz (u : Vec 2) (t : ℂ) : eval (Fin.cons t u) P = eval u c := by
    rw [← vertical_value]
    change (p.map (eval u)).eval t = _
    rw [he,Polynomial.map_C,Polynomial.eval_C]
  have eq : c = 0 := MvPolynomial.funext fun y => by
    simpa only [map_zero] using dom _ (poly_eval c) (fun x hx => by
      have h := (zeros (e x)).mpr (by simpa using hx)
      rwa [hz,pr] at h) y
  apply hn
  apply (finSuccEquiv ℂ 2).injective
  change p = _
  rw [he,eq,map_zero,map_zero]

/-- Complete ordinary-contact implication in ambient dimension three.
The prime hypersurface and its regular imaginary fibre, analytic inverse,
real trace and nonempty open contact region are all constructed. -/
theorem ordinary_three {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) (hx : InitialComponent V X) (gd : GoodDirection W X) :
    OrdinarySheet W X := by
  obtain ⟨A,hi,dom,reg⟩ := gd
  obtain ⟨e,pr,P,hP,zeros⟩ := vertical_equation hx hi dom
  let p := finSuccEquiv ℂ 2 P
  have irr : Irreducible p := hP.irreducible.map (finSuccEquiv ℂ 2)
  have deg := vertical_positive dom pr hP.ne_zero zeros
  obtain ⟨v,t,hr,hd⟩ := simple_imaginary_root _ irr deg
  let F (w : Vec 2 × ℂ) := eval (baseHeight.symm w) P
  have han : AnalyticAt ℂ F (imaginaryBase v,t) :=
    (polynomial_analytic P _).comp (baseHeight.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
  let q := p.map (eval (imaginaryBase v))
  have val (y) : q.eval y = F (imaginaryBase v,y) := vertical_value P _ y
  have der : HasDerivAt (fun y => F (imaginaryBase v,y)) (q.derivative.eval t) t :=
    (q.hasDerivAt t).congr_of_eventuallyEq (Eventually.of_forall (fun y => (val y).symm))
  exact contact_of_simple_imaginary h hx hi dom reg e pr v han ((val t).symm.trans hr) der hd
    (Eventually.of_forall zeros)

/-- Both of the ordinary geometric gates in dimension three at the actual
first nontrivial toric dimension. -/
theorem good_contact_three {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) (hx : InitialComponent V X) (t : FiberTest W X) :
    GoodDirection W X ∧ OrdinarySheet W X :=
  let hd := goodCone_three h hx t
  ⟨hd,ordinary_three h hx hd⟩

end EAC.ResultI.StrictCone
end
