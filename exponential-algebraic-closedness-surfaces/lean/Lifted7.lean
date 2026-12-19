module
public import WitnessCells
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}

def pairVars (n : ℕ) := joint (vars n) (pointVars n)

/-- The varying cube parameter is either fixed or affine in time. -/
theorem lift_graph (W : WitnessStrip n) {r : ℝ → Space n} {v : ℝ → Space W.q}
    (hr : intervalGraph false (vars n) r)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, r t ∈ W.S)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, cube (v t))
    (he : ∀ i, Expr true (timeVars (pairVars n)) (fun z => (v z.1 i:ℂ))) :
    intervalGraph true (pairVars n) (fun t => (r t,W.f (r t) (v t))) := by
  let U := timeVars (pairVars n)
  have ha : Form true U (fun z => z.1 ∈ Icc (0:ℝ) 1 ∧ r z.1 = z.2.1) := by
    apply Form.subst_input hr (by simp) (fun z : ℝ × Space n × Point n => (z.1,z.2.1))
    rintro _ (rfl|⟨f,hf,rfl⟩)
    · exact .var (.inl rfl)
    exact .var (Or.inr ⟨_,Or.inl ⟨_,hf,rfl⟩,rfl⟩)
  have hb : Form true U (fun z =>
      cube (v z.1) ∧ z.2.1 ∈ W.S ∧ W.f z.2.1 (v z.1) = z.2.2) := by
    apply W.graph.subst_input id (fun z : ℝ × Space n × Point n => (v z.1,z.2))
    rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨f,hf,rfl⟩)
    · exact he i
    exact .var (Or.inr ⟨_,hf,rfl⟩)
  apply (ha.conj hb).congr
  rintro ⟨t,x,p⟩
  change (t ∈ Icc (0:ℝ) 1 ∧ r t = x) ∧ (cube (v t) ∧ x ∈ W.S ∧ W.f x (v t) = p) ↔
    t ∈ Icc (0:ℝ) 1 ∧ (r t,W.f (r t) (v t)) = (x,p)
  constructor
  · rintro ⟨⟨ht,rfl⟩,_,_,rfl⟩
    exact ⟨ht,rfl⟩
  rintro ⟨ht,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨⟨ht,rfl⟩,hv t ht,hs t ht,rfl⟩

variable {E : Set (Point n)} (D : Display (q := q) F) (P : Pattern (ExpIndex n))

/-- A path with the actual additive and multiplicative witnesses retained. -/
def Lifted (E : Set (Point n)) :=
  ∃ (r : ℝ → Space n) (u : ℝ → Output ↥F.support) (p : ℝ → Point n),
    ArcOn (D.incidence E P) r u ∧
    ContinuousOn p (Icc (0:ℝ) 1) ∧
    intervalGraph true (pairVars n) (fun t => (r t,p t)) ∧
    ∀ t ∈ Icc (0:ℝ) 1, D.star E P (p t) ∧
      (∀ j, (p t).1 j = Complex.log ((p t).2 j) + (r t j:ℂ)*turn) ∧
      ratios F.support P (p t).2 = u t

theorem from_motion (W : WitnessStrip n)
    (ht : ∀ r ∈ W.S, ∀ v, cube v → Torus (W.f r v).2)
    (hh : Lives W (D.star E P)) (hm : (push W F.support P ht).Moves) :
    Lifted D P E := by
  let Z := push W F.support P ht
  have hr (x) (hx : x ∈ Z.S) (v) (hv : cube v) :
      D.incidence E P x (Z.f x v) := ⟨_,(hh x hx v hv).1,(hh x hx v hv).2,rfl⟩
  rcases hm with ⟨r,u,h,hc,hj,ha,han,hne⟩ | ⟨x,hx,v,hv,he⟩
  · have hs (t) (ht : t ∈ Icc (0:ℝ) 1) : r t ∈ Z.S := (h t ht).1
    have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : D.incidence E P (r t) (u t) := by
      rw [← (h t ht).2]
      exact hr _ (hs t ht) _ Z.inside
    refine ⟨r,u,fun t => W.f (r t) Z.middle,⟨hp,hc,hj,ha,han,hne⟩,
      (W.horizontal _ Z.inside).comp hc.fst (fun t h => hs t h),
      lift_graph W (v := fun _ => Z.middle) ha hs (fun _ _ => Z.inside)
        (fun i => .const (Z.middle i:ℂ)),fun t ht => ?_⟩
    exact ⟨(hh _ (hs t ht) _ Z.inside).1,(hh _ (hs t ht) _ Z.inside).2,(h t ht).2⟩
  · have hs : MapsTo (mix v Z.middle) (Icc (0:ℝ) 1) {y | cube y} :=
      fun _ h => segment hv Z.inside h
    have hpath := line_arc (cube_formula x) (Z.vertical_def hx) (fun _ _ => analyticAt_const)
      (Z.vertical x hx) (fun _ h => hr x hx _ h) hs he
    have hc := (segment_analytic v Z.middle).continuousOn.mono (subset_univ (Icc (0:ℝ) 1))
    refine ⟨_,_,W.f x ∘ mix v Z.middle,hpath,(W.vertical x hx).comp hc hs,
      lift_graph W (r := fun _ => x) (v := mix v Z.middle) hpath.2.2.2.1
        (fun _ _ => hx) (fun _ h => hs h) ?_,fun t h => ?_⟩
    · intro i
      have a : Expr true (timeVars (pairVars n)) (fun z => (z.1:ℂ)) := .var (.inl rfl)
      simpa only [mix,Complex.ofReal_add,Complex.ofReal_mul] using
        (Expr.const (v i:ℂ)).add (a.mul (.const (↑(Z.middle i - v i):ℂ)))
    exact ⟨(hh x hx _ (hs h)).1,(hh x hx _ (hs h)).2,rfl⟩

end EAC.ResultI.Count.HP
end
