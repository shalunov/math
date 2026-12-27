import OrdinalGroups1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

open IU1796.Groups
attribute [local instance] realSpace restricted codedSpace
universe v
variable {F : Subfield ℝ} {m : Model G K fixedTheta} {sl : Slots M C.{u}}
  {h : Selector.Closed M} {hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x}
  {pw : PowClosed G} {p : F} {hp : 2 < p}

def DiagramAt {a : Ordinal.{u}} (L : W.{u}) (i : a.ToType) {D : Type v}
    [NormedAddCommGroup D] [NormedSpace ℚ D] (P : IU1796.Presentation G Label.{u} D) :=
  ∃ y, Own M y ∧ G.holds (itemAt L i y) ∧ Diagram.Describes fixedK_uncountable.le y P

def LongList (m : Model G K fixedTheta) (sl : Slots M C.{u})
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) :=
  ∃ L, OrdList G powerIndex L ∧
    ∃ (E : Trace M Places.{u} → Type u) (_ : ∀ i, NormedAddCommGroup (E i))
      (_ : ∀ i, NormedSpace ℚ (E i))
      (Q : ∀ i, IU1796.Presentation G Label.{u} (E i))
      (T : ∀ i, Submodule F (Completion (E i))) (hn : ∀ i, ∀ x : T i, ‖x‖ ∈ F),
      (∀ i, DiagramAt L i.val (Q i) ∧ Completes (Q i) (T i) ∧
        Law hf pw (hn i) p (pos_of_two hp) ∧ AlgebraNames m sl hf (Q i) (T i)) ∧
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G Label.{u} D) (S : Submodule F (Completion D))
        (hs : ∀ x : S, ‖x‖ ∈ F), Completes P S → Law hf pw hs p (pos_of_two hp) →
        ∃ i, NamedSubspace P (Q i) S (T i)

def ShortList (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) :=
  ∀ j : Places.{u}, Has M j → ∀ L, OrdList G j.toOrd.val L →
  ∃ (a : Selector.Row.{u}) (H : Selector.Host h G hf pw p hp a),
    Has M a ∧ Code h G p.val a ∧ AlgebraNames m sl hf H.P H.T ∧
    ∀ i : j.toOrd.val.ToType, Has M i → ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℚ Y]
      (Q : IU1796.Presentation G Label.{u} Y) (T : Submodule F (Completion Y))
      (hn : ∀ x : T, ‖x‖ ∈ F), DiagramAt L i Q → Completes Q T →
      Law hf pw hn p (pos_of_two hp) →
      ¬NamedAdd H.P Q H.T T ∧ ¬NamedSubspace H.P Q H.T T

theorem long_list (k : AllKeys G)
    (t : ∃ U, DiagramCover.{u,v,u} m sl hf pw p hp Places U) :
    LongList.{u,v} m sl hf pw p hp := by
  obtain ⟨U,o,_,E,g,s,Q,T,hn,r,w⟩ := t
  obtain ⟨L,b,f⟩ := k.1.2 U o
  exact ⟨L,b,E,g,s,Q,T,hn,fun i => ⟨⟨_,(f _ i.property).2,(f _ i.property).1,(r i).1⟩,
    (r i).2⟩,w⟩

theorem short_list (k : AllKeys G) (lo : Lower.{u,v} m sl h hf pw p hp) :
    ShortList.{u,v} m sl h hf pw p hp := by
  intro j hj L r
  obtain ⟨U,o,_,f⟩ := (k.2 j hj).1 L r
  obtain ⟨a,H,b,c,n,e⟩ := (lo _ hj U o).1
  refine ⟨a,H,b,c,n,fun i hi Y _ _ Q T hn d t law => ?_⟩
  obtain ⟨y,hy,z,w⟩ := d
  exact e i hi _ Q T hn (move_diagram (f i hi _ hy z) w) t law

def OrdinalBanach (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p) :=
  LongList.{u,u} m sl hf pw p hp ∧ LongList.{u,u+1} m sl hf pw p hp ∧
  ShortList.{u,u} m sl h hf pw p hp ∧ ShortList.{u,u+1} m sl h hf pw p hp

theorem ordinal_banach (k : AllKeys G) (e : ExactDiagrams m sl h hf pw p hp) :
    OrdinalBanach m sl h hf pw p hp :=
  ⟨long_list k e.1,long_list k e.2.1,short_list k e.2.2.1,short_list k e.2.2.2⟩

end IU1796.WordHost
