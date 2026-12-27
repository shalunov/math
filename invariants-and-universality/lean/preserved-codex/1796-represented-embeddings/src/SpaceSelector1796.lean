import NamedIsometries1796

/-! One list of hosts, relative to the field of the very same generic.
The list contains codes. Different readings of a code are isometric. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost UniformSpace IU1796.Groups
universe u v
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {F : Subfield ℝ} {G : Generic M C.{u}}

structure Host (h : Closed M) (G : Generic M C.{u}) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x)
    (pw : PowClosed G) (p : F) (hp : 2 < p) (a : Row.{u}) where
  E : Type u
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℚ E]
  π : carrier h →ₗ[ℚ] E
  P : IU1796.Presentation G Label.{u} E
  T : Submodule F (Completion E)
  hn : ∀ x : T, ‖x‖ ∈ F
  form : Form h G a π
  desc : Presented h a π P
  complete : Completes P T
  law : Law hf pw hn p (pos_of_two hp)

attribute [instance] Host.normed Host.space

theorem realize :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, ∀ F : Subfield ℝ,
    ∀ (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p)
      (a : Row.{u}), Has M a → Code h G p.val a → Nonempty (Host h G hf pw p hp a) := by
  filter_upwards [present.{u,u},trace_space.{u,u} (B := C) Label.{u},
    named_complete.{u,u} (B := C) Label.{u}] with M pr tr cm G h F hf pw p hp a ha ok
  obtain ⟨E,_,_,π,f,k⟩ := quotient_row ok
  obtain ⟨P,q⟩ := pr G h a ha E π f
  obtain ⟨T,d,b,hn⟩ := tr G F hf E P
  exact ⟨⟨E,π,P,T,hn,f,q,cm G E P F T d b,(law_iff hf pw T b hn p hp).mpr k⟩⟩

def HostFamily (h : Closed M) (G : Generic M C.{u}) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x)
    (pw : PowClosed G) (p : F) (hp : 2 < p) : Prop :=
  ∃ L, SelectedRows h G p.val L ∧
    ∃ H : ∀ i : Trace M Places.{u}, Host h G hf pw p hp (decode (Raw.read L i.val)),
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G Label.{u} D) (S : Submodule F (Completion D))
        (hn : ∀ x : S, ‖x‖ ∈ F), Completes P S → Law hf pw hn p (pos_of_two hp) →
        ∃ i, Receives P (H i).P S (H i).T

theorem host_family :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, Conclusion G K fixedTheta →
      ∀ F : Subfield ℝ, ∀ (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G)
        (p : F) (hp : 2 < p), HostFamily.{u,v} h G hf pw p hp := by
  filter_upwards [selected.{u},realize.{u},measured.{u,v},present.{u,v},named_isometry.{u,v}]
    with M sel rz m pr iso G h c F hf pw p hp
  obtain ⟨L,s⟩ := sel G h c p.val ((hf _).mp p.property) ((two_coe F).symm.trans_lt hp)
  have slot (i : Trace M Places.{u}) := (s.2.2.1 _ i.property).2
  let H (i : Trace M Places.{u}) := Classical.choice (rz G h F hf pw p hp _ (slot i).1 (slot i).2)
  refine ⟨L,s,H,?_⟩
  intro D _ _ P S hn b law
  obtain ⟨a,ha,form⟩ := m G h D P
  obtain ⟨hd,_⟩ := b.2.1
  have k := code_of_form form ((law_iff hf pw S hd hn p hp).mp law)
  obtain ⟨i,hi,e⟩ := s.2.2.2 a ha k
  let j : Trace M Places.{u} := ⟨i,hi⟩
  have r : Form h G (decode (Raw.read L i)) (total h P) := by
    refine ⟨form.1,fun x q => (agree e x.val q).symm.trans ?_⟩
    rw [read_store]
    exact form.2 x q
  obtain ⟨P',d⟩ := pr G h _ (slot j).1 D _ r
  exact ⟨j,iso G h _ (slot j).1 D P P' _ (H j).P _ (H j).form (H j).desc d F S _
    b (H j).complete⟩

end IU1796.Selector
