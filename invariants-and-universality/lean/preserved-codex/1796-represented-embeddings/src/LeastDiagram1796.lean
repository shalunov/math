import DiagramCovers1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

attribute [local instance] realSpace restricted codedSpace
open IU1796.Groups
universe v
variable {F : Subfield ℝ}

def DiagramGap (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p)
    (J : Type u) (L : W.{u}) :=
  ∃ (a : Selector.Row.{u}) (H : Selector.Host h G hf pw p hp a),
    Has M a ∧ Code h G p.val a ∧ AlgebraNames m sl hf H.P H.T ∧
    ∀ i : J, Has M i → ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℚ Y]
      (Q : IU1796.Presentation G Label.{u} Y) (T : Submodule F (Completion Y))
      (hn : ∀ x : T, ‖x‖ ∈ F), Diagram.Describes fixedK_uncountable.le (Raw.read L i) Q →
      Completes Q T → Law hf pw hn p (pos_of_two hp) →
        ¬NamedAdd H.P Q H.T T ∧ ¬NamedSubspace H.P Q H.T T

theorem uncovered {m : Model G K fixedTheta} {sl : Slots M C.{u}} {h : Selector.Closed M}
    {hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x} {pw : PowClosed G} {p : F} {hp : 2 < p}
    {J : Type u} {L : W.{u}} (gap : DiagramGap.{u,v} m sl h hf pw p hp J L) :
    ¬DiagramCover.{u,u,v} m sl hf pw p hp J L := by
  obtain ⟨a,H,_,_,_,no⟩ := gap
  rintro ⟨_,_,E,g,s,Q,T,hn,r,cov⟩
  obtain ⟨i,some⟩ := cov H.E H.P H.T H.hn H.complete H.law
  obtain ⟨d,c,l,_⟩ := r i
  exact (no i.val i.property _ _ _ _ d c l).2 some

def Lower (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) :=
  ∀ j : Places.{u}, Has M j → ∀ L : W.{u}, Own M L →
    DiagramGap.{u,v} m sl h hf pw p hp j.toOrd.val.ToType L ∧
    ¬DiagramCover.{u,u,v} m sl hf pw p hp j.toOrd.val.ToType L

theorem diagram_lower :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (m : Model G K fixedTheta)
      (sl : Slots M C.{u}) (h : Selector.Closed M) (k : ClosedWords M) (F : Subfield ℝ)
      (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p),
      ShortNames G m sl h k hf pw p hp → Lower.{u,v} m sl h hf pw p hp := by
  filter_upwards [rejects.{u,v},
    diagonalS fun j : Places.{u} => diagonal (translate.{u,v} j.toOrd.val.ToType),
    diagonalS fun j : Places.{u} => diagonal fun U : W.{u} =>
      diagonalS fun i : j.toOrd.val.ToType => has (Selector.decode (Raw.read U i))]
    with M block tr ownb G m sl h k F hf pw p hp sn j hj L hl
  obtain ⟨U,hu,ev⟩ := tr _ hj _ hl
  obtain ⟨V,q,f,_,_,_,_,_,a,c,H,n,_,_,out⟩ := sn j hj U hu
  suffices gap : DiagramGap.{u,v} m sl h hf pw p hp j.toOrd.val.ToType L from
    ⟨gap,uncovered gap⟩
  refine ⟨_,H,a,c,n,fun i hi Y _ _ Q T hn d ct law => ?_⟩
  have bad := block G h F hf pw p hp _ _ _ _ (ownb _ hj _ hu _ hi) (out i hi).1
  exact bad Y Q T hn (ev G h i hi Y Q d) ct law

def ExactDiagrams (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) :=
  (∃ L, DiagramCover.{u,u,u} m sl hf pw p hp Places L) ∧
  (∃ L, DiagramCover.{u,u+1,u} m sl hf pw p hp Places L) ∧
  Lower.{u,u} m sl h hf pw p hp ∧ Lower.{u,u+1} m sl h hf pw p hp

end IU1796.WordHost
