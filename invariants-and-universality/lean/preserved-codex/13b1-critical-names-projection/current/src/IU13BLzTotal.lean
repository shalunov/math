import IU13BLzCylinder

/-! Borel inverse of a first projection on a total Borel graph, evaluated
entirely inside the common membership model. -/
namespace IU13B.ModelBT.Line
open IU16410 IU16410.ZFCModel Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b P f : M.obj}

/-- Every Borel piece of the graph projects to a Borel event, and two
graph points with the same first coordinate agree. -/
theorem injective_projection (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) :
    (∀ x y z, M.atPair f x y → M.atPair f x z → y = z) ∧
    ∀ W, BorelSquare M P t W → M.sub W f →
      ∃ A, M.mem A b ∧ ∀ x, M.mem x A ↔ ∃ y, M.atPair W x y :=
  ⟨fun _ _ _ a d => (map_at hf a).symm.trans (map_at hf d),
    fun _ v w => graph_projection l top s hp hf h v w⟩

/-- Restrict the given graph to the event on the second coordinate and
apply its internal injective Borel projection theorem. -/
theorem measurable_of_graph (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) : Measurable M L.X b f := by
  obtain ⟨single,project⟩ := injective_projection l top s hp hf h
  refine ⟨hf,fun V v => ?_⟩
  obtain ⟨W,w,a,d⟩ := graph_slice l top s hp hf h v
  obtain ⟨A,m,p⟩ := project W w a
  refine ⟨A,m,fun x => (p _).trans ?_⟩
  constructor
  · rintro ⟨y,u⟩
    obtain ⟨e,j⟩ := (slice_at hf d _ _).mp u
    have hx := (pair_domain hf e).1
    exact ⟨hx,single _ _ _ e (hf.2 _ hx).2 ▸ j⟩
  · rintro ⟨hx,u⟩
    exact ⟨_,(slice_at hf d _ _).mpr ⟨(hf.2 _ hx).2,u⟩⟩

theorem total_of_realBT (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (bt : L.RealBT t b) : L.TotalBT b := by
  intro g hg coincidence
  obtain ⟨R,p⟩ := M.cartesian L.X L.X
  have graph := graph_of_coincidences l top s bt p hg coincidence
  exact measurable_of_graph l top s p hg graph

/-- Both corollaries use the same order, field, topology and event algebra. -/
theorem both_consequences (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (bt : L.RealBT t b) : L.KernelBT t b ∧ L.TotalBT b :=
  ⟨kernel_of_realBT l top s bt,total_of_realBT l top s bt⟩

end IU13B.ModelBT.Line

namespace IU13B.ModelBT
open IU16410
universe u

/-- The two additional clauses do not impose a further consistency cost.
This is an equivalence of statements in each individual model. -/
theorem conclusion_iff_tests (M : ZFCModel.{u}) :
    Conclusion M ↔ CantorBT M ∧ ∃ L : Line M, L.Valid ∧
      ∃ t b, (∀ U, M.mem U t ↔ L.Open U) ∧ Generated M L.X t b ∧ L.RealBT t b := by
  constructor
  · rintro ⟨c,L,l,t,b,top,s,bt,_⟩
    exact ⟨c,L,l,t,b,top,s,bt⟩
  · rintro ⟨c,L,l,t,b,top,s,bt⟩
    exact ⟨c,L,l,t,b,top,s,bt,Line.both_consequences l top s bt⟩

end IU13B.ModelBT
