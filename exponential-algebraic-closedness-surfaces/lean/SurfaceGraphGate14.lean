module
public import SurfaceCountSemi14
public import Cylinder14
public import Slabs13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceCount
open Geo Product14
variable {b : Bool} {I : Type} {n r : ℕ}

def clippedGraph (g : (I → ℝ) → Space n → ℝ) (x : I → ℝ) : Set (Space (n+1)) :=
  {z | inBox z ∧ g x (Fin.tail z) = z 0}

theorem clipped_format {g : (I → ℝ) → Space n → ℝ} (h : SliceGraph b g) :
    Format b (clippedGraph g) := by
  let U := joint (parameters I) (vars (n+1))
  have hz : V b U Prod.snd := fun j => .var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have hx : V b U Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  exact (box_form hz).conj (h hx (z := fun a => Fin.tail a.2) (fun j => hz j.succ) (hz 0))

theorem clipped_dim (g : (I → ℝ) → Space n → ℝ) (x : I → ℝ) :
    DimLE n (clippedGraph g x) := by
  apply lower_of_empty
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let f := fun a : ℝ => Local.put a (Fin.tail z)
  have hc : Continuous f := Continuous.finCons (A := fun _ : Fin (n+1) => ℝ)
    continuous_id continuous_const
  have sub : f ⁻¹' interior (clippedGraph g x) ⊆ {g x (Fin.tail z)} := by
    intro a ha
    have e := (interior_subset ha : f a ∈ clippedGraph g x).2
    exact e.symm
  have e : f (z 0) = z := Fin.cons_self_tail z
  have h := interior_maximal sub (isOpen_interior.preimage hc)
    (show f (z 0) ∈ interior (clippedGraph g x) by rwa [e])
  rw [interior_singleton] at h
  exact h

/-- One genuinely two-input unknown, with the count and mixed-jet bound allowed to
depend on the *code of the scalar function* but not on any of its real parameters. -/
def GraphGate (b : Bool) (r : ℕ) :=
  ∀ {I : Type} [Fintype I] (g : (I → ℝ) → Space 2 → ℝ), SliceGraph b g →
    ∃ K B : ℕ, ∀ x, cover 2 r K B (clippedGraph g x)

def SurfaceAtlas (b : Bool) (r : ℕ) :=
  ∀ A : Set (Set (Space 3)), Family b A → (∀ X ∈ A, DimLE 2 X) →
    (∀ X ∈ A, ∀ x ∈ X, inBox x) → ∃ K B, ∀ X ∈ A, cover 2 r K B X

theorem graph_of_atlas (ha : SurfaceAtlas b r) : GraphGate b r := by
  intro I inst g h
  let A := Set.range (clippedGraph g)
  have hA : Family b A := ⟨I,inst,clippedGraph g,clipped_format h,fun _ hx => hx⟩
  obtain ⟨K,B,hK⟩ := ha A hA (by rintro _ ⟨x,rfl⟩; exact clipped_dim g x)
    (by rintro _ ⟨x,rfl⟩ z hz; exact hz.1)
  exact ⟨K,B,fun x => hK _ (mem_range_self x)⟩

theorem gather {J : Type} [Fintype J] {p r n : ℕ} {k : J → ℕ} {B : ℕ}
    (S : J → Set (Space n)) {X : Set (Space n)}
    (h : ∀ i, cover p r (k i) B (S i))
    (hs : ∀ v ∈ X, ∃ i, v ∈ S i) :
    cover p r (Fintype.card (Σ i, Fin (k i))) B X := by
  classical
  choose f hg hc using h
  let e := Fintype.equivFin (Σ i, Fin (k i))
  refine ⟨fun i => f (e.symm i).1 (e.symm i).2,fun i => hg _ _,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := hs v hv
  obtain ⟨j,t,ht,he⟩ := hc _ _ hi
  exact ⟨e ⟨i,j⟩,t,ht,(congrArg (fun q : Σ a, Fin (k a) => f q.1 q.2 t) (e.symm_apply_apply ⟨i,j⟩)).trans he⟩

theorem increase {p r n k a d : ℕ} {X : Set (Space n)} (h : cover p r k a X) (h' : a ≤ d) :
    cover p r k d X := by
  obtain ⟨f,hf,hc⟩ := h
  exact ⟨f,fun i j => (hf i j).mono h',hc⟩

theorem from_graph (hr : 0 < r) (u : Scalar b)
    (drop : ∀ {I : Type} {F : (I → ℝ) → Set (Space 3)}, Format b F →
      ∀ x, DimLE 2 (F x) → DimLE 1 (bad F x)) (graph : GraphGate b r) :
    SurfaceAtlas b r := by
  classical
  intro A hA hd hb
  obtain ⟨I,inst,F,hf,hA⟩ := hA
  let E := {Y : Set (Space 2) | ∃ x, F x ∈ A ∧ Y = bad F x}
  have hE : Family b E := ⟨I,inst,bad F,bad_def hf,by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩⟩
  have heD : ∀ Y ∈ E, DimLE 1 Y := by
    rintro _ ⟨x,hx,rfl⟩
    exact drop hf x (hd _ hx)
  have heB : ∀ Y ∈ E, ∀ z ∈ Y, inBox z := by
    rintro _ ⟨x,hx,rfl⟩ z ⟨y,hy⟩ j
    exact hb _ hx _ (interior_subset (s := {v : ℝ | Local.put v z ∈ F x}) hy) j.succ
  obtain ⟨C,hC⟩ := uniform_jets 2 hr
  obtain ⟨k,hk⟩ := hC u E hE heD heB
  obtain ⟨l,d,hc⟩ := cylinders (A := E) hr ⟨k,C,hk⟩
  obtain ⟨N,g,hg,hs⟩ := sheets u hf
  choose ks bs hg' using fun i => graph (g i) (hg i)
  let J := Option (Fin N)
  let num : J → ℕ := fun i => i.elim l ks
  let bound : J → ℕ := fun i => i.elim d bs
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  refine ⟨Fintype.card (Σ i : J, Fin (num i)),B,?_⟩
  intro X hx
  obtain ⟨x,rfl⟩ := hA X hx
  let cyl := {z ∈ F x | Fin.tail z ∈ bad F x}
  let S : J → Set (Space 3) := fun i => i.elim cyl (fun j => clippedGraph (g j) x)
  apply gather (k := num) S
  · intro i
    apply increase (a := bound i) _ (hB (mem_range_self i))
    cases i with
    | none =>
      exact hc _ ⟨x,hx,rfl⟩ cyl (fun z hz => ⟨hz.2,hb _ hx z hz.1 0⟩)
    | some j => exact hg' j x
  intro z hz
  have he : Local.put (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
  rcases hs x (Fin.tail z) (z 0) (he ▸ hz) with h|⟨i,hi⟩
  · exact ⟨none,hz,h⟩
  exact ⟨some i,hb _ hx z hz,hi⟩

/-- The first actual analytic surface obligation, with no lost hypotheses or conclusion. -/
theorem surface_iff (hr : 0 < r) :
    UnitCharts 3 2 r ↔ Local.Unary ∧ GraphGate true r :=
  ⟨fun h => ⟨unary_of_two hr h,graph_of_atlas h⟩,
    fun h => from_graph hr (of_unary h.1) (fun hf x hd => bad_lower h.1 hf x hd) h.2⟩

/-- In the semialgebraic language only the genuinely bivariate scalar graph gate remains. -/
theorem semi_surface_iff (hr : 0 < r) : SurfaceAtlas false r ↔ GraphGate false r :=
  ⟨graph_of_atlas,from_graph hr scalar_false (fun hf x hd => semi_bad_lower hf x hd)⟩

end EAC.ResultI.Count.HP.Uniform.SurfaceCount
end
