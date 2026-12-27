import CubeProjection1796

/-! Smallness, metrizability, and the actual word laws on the quotient.
The enumeration witnesses use the labels of this very hull. -/
noncomputable section
namespace IU1796.Groups
open Filter Topology Cardinal EastonBV EastonBV.Name IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost Points
open InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {A D : WTests.{u}} {a : Local M A} {d : Local M D}

def IsMetric (s : Base G a) : Prop :=
  letI := s.basis.topology
  TopologicalSpace.MetrizableSpace (Points G a)

theorem gaugeMetric {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] (V : ℕ → Set X) (u : ∀ n, V n ∈ 𝓝 (1 : X))
    (v : ∀ S ∈ 𝓝 (1 : X), ∃ n, V n ⊆ S) : TopologicalSpace.MetrizableSpace X := by
  obtain ⟨Q,_,_,hi⟩ := exists_generating_leftGauges V u v
  exact (show IsEmbedding (fun x i => gaugeCoordinate Q i x) from ⟨hi,hi.injective⟩).metrizableSpace

theorem metricAux (s : Base G a) (j : ℕ → Trace M Label.{u})
    (cof : ∀ i, ∃ n, U G a (j n) ⊆ U G a i) : IsMetric s := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  let _ := s.separated
  let V (n : ℕ) := U G a (j n)
  refine gaugeMetric V (fun n => s.basis_at.mem_of_mem (i := j n) trivial) ?_
  intro S h
  obtain ⟨i,_,e⟩ := s.basis_at.mem_iff.mp h
  obtain ⟨n,g⟩ := cof i
  exact ⟨n,g.trans e⟩

theorem metric (A : WTests.{u}) (p : CountableBased A) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ a : Local M A, ∀ s : Base G a, IsMetric s := by
  obtain ⟨f,hf⟩ := p.2
  filter_upwards [IU1796.countably (fun n => has (f n))] with M k G a s
  refine metricAux s (fun n => ⟨f n,k n⟩) ?_
  intro i
  obtain ⟨n,g⟩ := hf i.val
  exact ⟨n,fun x hx => G.mono (g x.raw) hx⟩

def Enumerated (G : Generic M C.{u}) {A : WTests.{u}} (a : Local M A) : Prop :=
  ∃ f : Trace M Label.{u} → Points G a, Function.Surjective f ∧
    ∃ L : W.{u}, Own M L ∧ IU1794.Extension.Reads G Label.{u} L ∧
      ∀ i, Same G (IU1632.Raw.read L i.val) (f i).raw

theorem enumerated (A : WTests.{u}) (p : Based A) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ a : Local M A, Enumerated G a := by
  obtain ⟨e⟩ := p.1
  let L := IU1631.graph e.d
  have t (x : W.{u}) := Truth.someS fun i => Truth.atom (beq x (e.d i))
  unfold Truth at t
  filter_upwards [own L,diagonalS fun i => own (e.d i),diagonal t,
    (truth_reads Label.{u} L).yes (IU1632.Raw.family_graph e.d).1] with M o k h r G a
  let f (i : Trace M Label.{u}) := make a _ (k _ i.property) (G.mono (e.full i.val).ge G.top)
  refine ⟨f,?_,L,o,r G,fun i => Same.trans (G.mono (IU1631.graph_read e.d _).ge G.top)
    (Same.symm (raw_make _ _ _ _))⟩
  intro x
  obtain ⟨i,hi,g⟩ := (h _ x.owned G).mp (G.mono (e.onto _) x.full)
  exact ⟨⟨i,hi⟩,Points.ext (Same.trans (raw_make _ _ _ _) (Same.symm g))⟩

def Interpreted (G : Generic M C.{u}) (A : WTests.{u}) : Prop :=
  ∃ (a : Local M A) (s : Base G a),
    Enumerated G a ∧
    (CountableBased A → IsMetric s) ∧
    (Commuting A → ∀ x y : Points G a, x*y = y*x) ∧
    (∀ T, Laws T A → SatisfiesGroupIdentities (Points G a) T) ∧
    (∀ D : WTests.{u}, ∀ d : Local M D, ∀ t : Base G d, Into G D A ↔ Named s t)

theorem interpreted : ∀ᶠ M in club, ∀ G : Generic M C.{u},
    ∀ A : WTests.{u}, Own M A → Based A → Interpreted G A := by
  have e (A : WTests.{u}) :
      ∀ᶠ M in club, Based A → ∀ G : Generic M C.{u}, Interpreted G A := by
    by_cases p : Based A
    · have q : ∀ᶠ M in club, CountableBased A → ∀ G : Generic M C.{u},
          ∀ a : Local M A, ∀ s : Base G a, IsMetric s := by
        by_cases b : CountableBased A
        · exact (metric A b).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (b h).elim
      filter_upwards [local_data A,base_of A p,enumerated A p,q] with M a h k m _ G
      exact ⟨a,h G a,k G a,fun c => m c G _ _,Points.comm,
        fun _ => Points.identities,fun _ _ t => embedding_iff _ t⟩
    · exact Eventually.of_forall fun _ h => (p h).elim
  exact (diagonal e).mono fun _ h G A ha p => h A ha p G

end IU1796.Groups
