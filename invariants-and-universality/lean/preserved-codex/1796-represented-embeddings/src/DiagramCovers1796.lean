import DiagramRows1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

attribute [local instance] realSpace restricted codedSpace
open IU1796.Groups
universe v w
variable {F : Subfield ℝ} {hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x} {pw : PowClosed G}
  {p : F} {hp : 2 < p}

theorem inclusion {D : Type v} [NormedAddCommGroup D] [NormedSpace ℚ D]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℚ E]
    {P : IU1796.Presentation G Label.{u} D} {Q : IU1796.Presentation G Label.{u} E}
    {S : Submodule F (Completion D)} {T : Submodule F (Completion E)}
    (r : Receives P Q S T) : NamedSubspace P Q S T := by
  obtain ⟨e,R,o,v⟩ := r
  let g : T ≃L[F] (⊤ : Submodule F T) :=
    { toFun := fun x => ⟨x,Submodule.mem_top⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact ⟨⊤,e.toContinuousLinearEquiv.trans g,R,o,v⟩

def DiagramCover (m : Model G K fixedTheta) (sl : Slots M C.{u})
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p)
    (J : Type u) (L : W.{u}) : Prop :=
  Own M L ∧ IU1794.Extension.Reads G J L ∧
    ∃ (E : Trace M J → Type w) (_ : ∀ i, NormedAddCommGroup (E i))
      (_ : ∀ i, NormedSpace ℚ (E i))
      (Q : ∀ i, IU1796.Presentation G Label.{u} (E i))
      (T : ∀ i, Submodule F (Completion (E i))) (hn : ∀ i, ∀ x : T i, ‖x‖ ∈ F),
      (∀ i, Diagram.Describes fixedK_uncountable.le (Raw.read L i.val) (Q i) ∧
        Completes (Q i) (T i) ∧ Law hf pw (hn i) p (pos_of_two hp) ∧
        AlgebraNames m sl hf (Q i) (T i)) ∧
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G Label.{u} D) (S : Submodule F (Completion D))
        (hs : ∀ x : S, ‖x‖ ∈ F), Completes P S → Law hf pw hs p (pos_of_two hp) →
        ∃ i, NamedSubspace P (Q i) S (T i)

def DiagramUpper (G : Generic M C.{u}) : Prop :=
  ∀ (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M) (F : Subfield ℝ)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p),
    RealizedFamily.{u,v} m sl h hf pw p hp →
      ∃ L, DiagramCover.{u,v,u} m sl hf pw p hp Places L

theorem diagram_upper : ∀ᶠ M in club, ∀ G : Generic M C.{u}, DiagramUpper.{u,v} G := by
  let f (L : W.{u}) (i : Places.{u}) := descriptor (Selector.decode (Raw.read L i))
  have a (L : W.{u}) := (own (IU1631.graph (f L))).and
    ((truth_reads _ _).yes (Raw.family_graph (f L)).1)
  filter_upwards [diagonal a] with M b G m sl h F hf pw p hp cov
  obtain ⟨L,r,H,n,k⟩ := cov
  obtain ⟨o,t⟩ := b _ r.1
  refine ⟨_,o,t G,fun i => (H i).E,fun i => (H i).normed,fun i => (H i).space,
    fun i => (H i).P,fun i => (H i).T,fun i => (H i).hn,fun i => ⟨?_,(H i).complete,
      (H i).law,n i⟩,?_⟩
  · exact move_diagram (G.mono (IU1631.graph_read (f L) i.val).ge G.top) (H i).desc.2
  · intro D _ _ P S hs c l
    obtain ⟨i,u⟩ := k D P S hs c l
    exact ⟨i,inclusion u⟩

end IU1796.WordHost
