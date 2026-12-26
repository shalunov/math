import IU851Completion
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 3400

theorem has_borel_value {μ : M.obj} (m : BorelProb M μ) (A : M.obj) :
    Borel M A ↔ ∃ z, M.atPair μ A z := by
  constructor
  · intro a
    exact ⟨_,(m.graph _).mpr ⟨A,a,rfl⟩⟩
  · rintro ⟨z,h⟩
    obtain ⟨B,b,eq⟩ := (m.graph _).mp h
    exact (op_inj (M:=M) eq).1.symm ▸ b

theorem borel_carrier {μ : M.obj} (m : BorelProb M μ) :
    ∃ D, ∀ A, M.mem A D ↔ Borel M A := by
  obtain ⟨B,s⟩ := sep (M.power (C M)) (p:=fun A => ∃ z, M.atPair μ A z)
    (by unfold Sets.atPair; fo)
  refine ⟨B,fun A => ?_⟩
  rw [s,←has_borel_value m,M.power_spec]
  exact ⟨And.right,fun a => ⟨a.1,a⟩⟩

/-- An actual graph in M, not an externally chosen collection of hulls. -/
def CompletionGraph (M : Model.{u}) (μ g : M.obj) :=
  ∀ t, M.mem t g ↔ ∃ A z, CompletedAt M μ A z ∧ t = M.ordered A z

private theorem read_bound {μ A : M.obj} (m : BorelProb M μ) (a : Borel M A) :
    M.mem (read M μ A) (M.sUnion (M.sUnion μ)) := by
  have pair : M.mem (M.ordered A (read M μ A)) μ := (m.graph _).mpr ⟨A,a,rfl⟩
  exact (M.union_spec _ _).mpr ⟨M.pair A (read M μ A),
    (M.union_spec _ _).mpr ⟨_,pair,(M.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (M.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem completion_exists {μ : M.obj} (m : BorelProb M μ) :
    ∃ g, CompletionGraph M μ g := by
  obtain ⟨D,hd⟩ := borel_carrier m
  let U := cup M (M.power (C M)) (M.sUnion (M.sUnion μ))
  have d : IU823FO.D (base M) (fun t => ∃ A z, CompletedAt M μ A z ∧ t = M.ordered A z) := by
    simp only [CompletedAt,AEEqual,←hd,Sets.sub]
    fo
  obtain ⟨g,hg⟩ := sep (M.power (M.power U)) d
  refine ⟨g,fun t => (hg t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨A,z,⟨sa,B,b,_,rfl⟩,rfl⟩ := h
  have u : M.mem A U := (mem_cup _ _ _).mpr (.inl ((M.power_spec _ _).mpr sa))
  have v : M.mem (read M μ B) U := (mem_cup _ _ _).mpr (.inr (read_bound m b))
  apply (M.power_spec _ _).mpr
  intro X hx
  rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro y hy <;>
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

theorem CompletionGraph.at_iff {μ g : M.obj} (h : CompletionGraph M μ g) (A z : M.obj) :
    M.atPair g A z ↔ CompletedAt M μ A z := by
  constructor
  · intro a
    obtain ⟨B,w,e,p⟩ := (h _).mp a
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) p
    exact e
  · exact fun e => (h _).mpr ⟨A,z,e,rfl⟩

theorem CompletionGraph.value {μ g A z : M.obj} (h : CompletionGraph M μ g)
    (m : BorelProb M μ) (a : CompletedAt M μ A z) : read M g A = z :=
  pick_spec ((h.at_iff _ _).mpr a)
    (fun _ t => completed_unique m ((h.at_iff _ _).mp t) a)

theorem CompletionGraph.restrict {μ g : M.obj} (h : CompletionGraph M μ g)
    (m : BorelProb M μ) (A z : M.obj) :
    M.atPair μ A z ↔ Borel M A ∧ M.atPair g A z := by
  have base (b : Borel M A) : CompletedAt M μ A (read M μ A) :=
    ⟨b.1,A,b,⟨M.empty,borel_empty M,m.zero,fun _ _ _ => Iff.rfl⟩,rfl⟩
  constructor
  · intro p
    have b := (has_borel_value m A).mpr ⟨z,p⟩
    have v : read M μ A = z := graph_read m.graph b rfl |>.trans
      (by
        obtain ⟨X,_,e⟩ := (m.graph _).mp p
        obtain ⟨rfl,r⟩ := op_inj (M:=M) e
        exact r.symm)
    exact ⟨b,(h.at_iff _ _).mpr (v ▸ base b)⟩
  · rintro ⟨b,p⟩
    have v := completed_unique m ((h.at_iff _ _).mp p) (base b)
    exact (m.graph _).mpr ⟨A,b,congrArg (M.ordered A) v⟩

theorem good_section_set {μ : M.obj} (m : BorelProb M μ) (Y W H : M.obj) :
    ∃ G, ∀ y, M.mem y G ↔ M.mem y Y ∧
      AEEqual M μ (hit M Y W H) (col M H y) := by
  obtain ⟨D,hd⟩ := borel_carrier m
  apply sep (p:=fun y => AEEqual M μ (hit M Y W H) (col M H y))
  simp only [AEEqual,←hd,mem_col,Sets.atPair]
  fo

theorem often_sections {μ Y W : M.obj} (m : BorelProb M μ) (h : Ultra M Y W) (H : M.obj) :
    (Often M W fun y => AEEqual M μ (hit M Y W H) (col M H y)) ↔
    ∃ G, M.mem G W ∧ ∀ y, M.mem y G ↔ M.mem y Y ∧
      AEEqual M μ (hit M Y W H) (col M H y) := by
  constructor
  · rintro ⟨B,b,g⟩
    obtain ⟨G,e⟩ := good_section_set m Y W H
    have sub := (M.power_spec Y B).mp (h.typed B b)
    exact ⟨G,h.up _ _ b (fun y hy => (e y).mpr ⟨sub y hy,g y hy⟩)
      (fun y hy => ((e y).mp hy).1),e⟩
  · rintro ⟨G,u,e⟩
    exact ⟨G,u,fun y hy => ((e y).mp hy).2⟩

#print axioms completion_exists
#print axioms CompletionGraph.restrict
#print axioms often_sections
end IU851
