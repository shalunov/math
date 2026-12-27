import ExcludedRows1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

attribute [local instance] realSpace restricted codedSpace
open IU1796.Groups
universe v

def ClosedGraphs (G : Generic M C.{u}) : Prop :=
  ∀ L, Own M L → ∀ R, Own M R → ∃ U : W.{u}, Own M U ∧
    ∀ z, Own M z → ∀ w, Own M w → (In G (pair z w) U ↔ In G z rows ∧ In G w rows ∧
      ∃ y, Own M y ∧ In G (pair z y) L ∧ In G (pair y w) R)

theorem closed_graphs : ∀ᶠ M in club, ∀ G : Generic M C.{u}, ClosedGraphs G := by
  have a (L R z w : W.{u}) := Truth.some fun y : W.{u} =>
    (Truth.atom (mem (pair z y) L)).and (Truth.atom (mem (pair y w) R))
  unfold Truth at a
  filter_upwards [diagonal fun L => diagonal fun R =>
    (own (graphComp rows rows L R)).and (diagonal fun z => diagonal (a L R z))]
    with M f G L hl R hr
  obtain ⟨o,e⟩ := f _ hl _ hr
  refine ⟨_,o,fun z hz w hw => ?_⟩
  rw [In,comp_read,G.inf,G.inf,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => e _ hz _ hw G

variable {F : Subfield ℝ} {D E : Type u} [NormedAddCommGroup D] [NormedSpace ℚ D]
  [NormedAddCommGroup E] [NormedSpace ℚ E]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℚ Y]
  {P : IU1796.Presentation G Label.{u} D} {S : Submodule F (Completion D)}
  {Q : IU1796.Presentation G Label.{u} Y} {T : Submodule F (Completion Y)}
  {Q' : IU1796.Presentation G Label.{u} E} {T' : Submodule F (Completion E)}

theorem NamedAdd.post (hg : ClosedGraphs G) (st : StreamExtent.{u,v} G)
    (a : NamedAdd P Q S T) (c : Completes Q T) (e : Receives Q Q' T T') :
    NamedAdd P Q' S T' := by
  obtain ⟨j,hj,L,hl,b⟩ := a
  obtain ⟨i,R,hr,d⟩ := e
  obtain ⟨U,hu,u⟩ := hg L hl R hr
  refine ⟨i.toLinearEquiv.toLinearMap.toAddMonoidHom.comp j,
    i.isometry.isEmbedding.comp hj,U,hu,fun x z hz sz w hw => ?_⟩
  rw [u _ hz _ hw]
  constructor
  · rintro ⟨_,_,y,hy,t,v⟩
    exact (d _ _ hy ((b x _ hz sz _ hy).mp t) _ hw).mp v
  · intro sw
    obtain ⟨y,hy,sy⟩ := ((st.2 Y Q).2 F T c) (j x)
    exact ⟨stream_mem sz,stream_mem sw,y,hy,(b x _ hz sz _ hy).mpr sy,
      (d _ _ hy sy _ hw).mpr sw⟩

def Rejects (h : Selector.Closed M) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x)
    (pw : PowClosed G) (p : F) (hp : 2 < p) (P : IU1796.Presentation G Label.{u} D)
    (S : Submodule F (Completion D)) (b : Selector.Row.{u}) : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℚ Y]
    (Q : IU1796.Presentation G Label.{u} Y) (T : Submodule F (Completion Y))
    (hn : ∀ x : T, ‖x‖ ∈ F), Form h G b (total h Q) → Completes Q T →
    Law hf pw hn p (pos_of_two hp) → ¬NamedAdd P Q S T ∧ ¬NamedSubspace P Q S T

theorem rejects :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (h : Selector.Closed M) (F : Subfield ℝ)
      (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p)
      (D : Type u) [NormedAddCommGroup D] [NormedSpace ℚ D]
      (P : IU1796.Presentation G Label.{u} D) (S : Submodule F (Completion D))
      (b : Selector.Row.{u}), Has M b → Excluded G F h P S b →
        Rejects.{u,v} h hf pw p hp P S b := by
  filter_upwards [closed_graphs.{u},stream_extent.{u,v},Selector.realize.{u},
    present.{u,v},named_isometry.{u,v}] with M g st z pr iso G h F hf pw p hp D _ _ P S b hb no
      Y _ _ Q T hn f c law
  obtain ⟨hd,_⟩ := c.2.1
  have code := code_of_form f ((law_iff hf pw T hd hn p hp).mp law)
  obtain ⟨H⟩ := z G h F hf pw p hp _ hb code
  obtain ⟨Q',d⟩ := pr G h b hb Y _ f
  have k := iso G h b hb Y Q Q' _ H.P _ H.form H.desc d F T _ c H.complete
  have block : ¬NamedAdd P Q S T := fun u => no _ _ _ _ H.form H.desc H.complete
    (u.post (g G) (st G) c k)
  exact ⟨block,fun e => block e.additive⟩

end IU1796.WordHost
