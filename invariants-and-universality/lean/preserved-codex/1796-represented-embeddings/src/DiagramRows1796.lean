import ShortNames1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

universe v

def addTable (y : W.{u}) : AddTab.{u} := fun i j k =>
  mem (checked C (Diagram.address fixedK_uncountable.le (.inl (i,j,k)))) y

def ratTable (y : W.{u}) : SmulTab.{u} := fun r i j =>
  mem (checked C (Diagram.address fixedK_uncountable.le (.inr (.inl (⟨r⟩,i,j))))) y

def normTable (y : W.{u}) (i : Label.{u}) (q : ℚ) : C.{u} :=
  mem (checked C (Diagram.address fixedK_uncountable.le (.inr (.inr (i,⟨q⟩))))) y

theorem move_diagram {E : Type v} [NormedAddCommGroup E] [NormedSpace ℚ E]
    {Q : IU1796.Presentation G Label.{u} E} {x y : W.{u}} (s : Same G x y)
    (d : Diagram.Describes fixedK_uncountable.le y Q) :
    Diagram.Describes fixedK_uncountable.le x Q := by
  have e (z : W.{u}) : In G z x ↔ In G z y := ⟨fun h => h.move (reflexive _ _) s,
    fun h => h.move (reflexive _ _) s.symm⟩
  exact ⟨fun i j k => (e _).trans (d.1 i j k),fun q i k => (e _).trans (d.2.1 q i k),
    fun i q => (e _).trans (d.2.2 i q)⟩

theorem measure_diagram (y : W.{u}) :
    ∃ b : Selector.Row.{u}, ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Selector.Closed M,
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G Label.{u} D), Diagram.Describes fixedK_uncountable.le y P →
          Form h G b (total h P) := by
  choose f e using row_label.{u,v} (addTable y) (ratTable y)
  have t (x : Vec.{u}) (q : ℚ) := Truth.someS fun i =>
    (Truth.atom (f x i)).and (Truth.atom (normTable y i q))
  unfold Truth at t
  refine ⟨fun x q => ⨆ i, f x i ⊓ normTable y i q,?_⟩
  filter_upwards [diagonalS fun x => (e x).and (countably (t x))] with M a G h D _ _ P d
  refine ⟨fun w => ?_,fun x q => ?_⟩
  · obtain ⟨i,rfl⟩ := P.onto w
    exact ⟨_,gen_eq h P i⟩
  obtain ⟨ev,r⟩ := a _ x.property
  obtain ⟨i,eq,u⟩ := ev G D P ⟨d.1,d.2.1⟩
  change G.holds _ ↔ _ < ‖lin P x.val‖
  rw [← eq,← d.2.2]
  refine (r q G).trans ⟨?_,fun b => ⟨_,i.property,(u _).mpr rfl,b⟩⟩
  rintro ⟨j,hj,b,n⟩
  rw [(u ⟨j,hj⟩).mp b]
  exact n

theorem translate (J : Type u) (L : W.{u}) :
    ∀ᶠ M in club, ∃ U : W.{u}, Own M U ∧ ∀ G : Generic M C.{u}, ∀ h : Selector.Closed M,
      ∀ i : J, Has M i → ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
      (P : IU1796.Presentation G Label.{u} D),
      Diagram.Describes fixedK_uncountable.le (Raw.read L i) P →
        Form h G (Selector.decode (Raw.read U i)) (total h P) := by
  choose b r using fun i : J => measure_diagram.{u,v} (Raw.read L i)
  let U := IU1631.graph fun i => store (b i)
  filter_upwards [own U,diagonalS r] with M a v
  refine ⟨U,a,fun G h i hi D _ _ P d => ?_⟩
  have e : Same G (Raw.read U i) (store (b i)) :=
    G.mono (IU1631.graph_read (fun j => store (b j)) i).ge G.top
  have f := v _ hi G h D P d
  refine ⟨f.1,fun x q => (agree e x.val q).trans ?_⟩
  rw [read_store]
  exact f.2 x q

end IU1796.WordHost
