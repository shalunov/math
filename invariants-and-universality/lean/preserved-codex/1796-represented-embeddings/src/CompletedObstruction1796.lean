import IntegralEmbedding1796

/-! Realize a selected guest in the same cut field. Choose a rational
q strictly between 2 and the requested p before using the obstruction.
The monotonicity estimate transfers the midpoint law at q to p. -/
noncomputable section
namespace IU1796.WordHost
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector IU1796.Groups
open ZeroQuot
universe u
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}

theorem raise {q r : ℝ} (hq : 2 < q) (le : q ≤ r) {h : Selector.Closed M}
    {a : Selector.Row.{u}} (c : Code h G q a) : Code h G r a := by
  obtain ⟨g,l,b⟩ := c
  exact ⟨g,fun x y => clarkson_mono (apply_nonneg g _) (apply_nonneg g _)
    (apply_nonneg g _) (apply_nonneg g _) (by linarith : 0 < q) le (l x y),b⟩

def Realized (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (k : ClosedWords M) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G)
    (p : F) (hp : 2 < p) (B : WTests.{u}) :=
  ∃ (V : Field.{u}) (q : ℚ) (f : Frame V q),
    tests V = B ∧ BanachField q V ∧ 2 < (q : ℝ) ∧ (q : ℝ) < p.val ∧
    Has M (cuts f) ∧ Code h G p.val (cuts f) ∧
    ∃ H : Selector.Host h G hf pw p hp (cuts f),
      AlgebraNames m sl hf H.P H.T ∧ ExactBalls G V k H.π ∧
      ∀ (d : Local M (tests V)) (s : Base G d), Bridge k s H

theorem realize_good (q : ℚ) (B : WTests.{u}) :
    ∀ᶠ M in club, Good q B → 2 < (q : ℝ) → ∀ G : Generic M C.{u},
      ∀ (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
        (k : ClosedWords M) (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x)
        (pw : PowClosed G) (p : F) (hp : 2 < p), (q : ℝ) < p.val → Realized m sl h k hf pw p hp B := by
  by_cases b : Good q B
  · obtain ⟨V,g,⟨f⟩,rfl⟩ := b
    filter_upwards [word_code f,read_balls f,Selector.realize.{u},integral_embedding V,
      algebra_names.{u,u}] with M c r z e a _ hq G m sl h k F hf pw p hp lt
    obtain ⟨own',law⟩ := c G h
    have code := raise hq lt.le law
    obtain ⟨H⟩ := z G h F hf pw p hp _ own' code
    have balls := r G h k _ _ H.form
    exact ⟨V,q,f,rfl,g,hq,lt,own',code,H,
      a G m sl F hf h _ own' H.E H.π H.P H.T H.form H.desc,balls,
      e G h k F hf pw p hp _ own' H balls⟩
  · exact Eventually.of_forall fun _ x => (b x).elim

def Via (G : Generic M C.{u}) (D : WTests.{u}) (F : Subfield ℝ)
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℚ X]
    (P : IU1796.Presentation G Label.{u} X) (S : Submodule F (Completion X)) : Prop :=
  ∃ (d : Local M D) (t : Base G d),
    letI := t.basis.topology
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℚ Y)
      (Q : IU1796.Presentation G Label.{u} Y) (T : Submodule F (Completion Y))
      (j : Multiplicative T →* Points G d) (V : Submodule F T) (e : S ≃L[F] V) (E J : W.{u}),
      Completes Q T ∧ IsEmbedding j ∧ Own M E ∧ Own M J ∧
      (∀ x : S, ∀ z, Own M z → StreamPoint P x.val z → ∀ w, Own M w →
        (In G (pair z w) E ↔ StreamPoint Q (e x).val.val w)) ∧
      (∀ y : T, ∀ w, Own M w → StreamPoint Q y.val w → ∀ r : Points G d,
        In G (pair w r.raw) J ↔ j (Multiplicative.ofAdd y) = r)

theorem blocked :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (h : Selector.Closed M) (k : ClosedWords M)
      (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G)
      (p : F) (hp : 2 < p) (a : Selector.Row.{u}) (H : Selector.Host h G hf pw p hp a)
      (V : Field.{u}) (d : Local M (tests V)) (s : Base G d), Bridge k s H →
      ∀ D, Via G D F H.P H.T → ByMap G D (tests V) := by
  filter_upwards [restrict_streams.{u,u}] with M r G h k F hf pw p hp a H V d s b D v
  obtain ⟨i,hi,_,hI,_,_,graph⟩ := b
  obtain ⟨u,t,Y,n,w,Q,T,j,Z,e,E,J,c,hj,hE,hJ,v₁,v₂⟩ := v
  exact ⟨d,s,u,t,r G F _ _ d u s t ⟨H.E,Y,H.normed,H.space,n,w,H.P,Q,H.T,T,i,j,Z,e,
    _,E,J,H.complete,c,hi,hj,hI,hE,hJ,graph,v₁,v₂⟩⟩

end IU1796.WordHost
