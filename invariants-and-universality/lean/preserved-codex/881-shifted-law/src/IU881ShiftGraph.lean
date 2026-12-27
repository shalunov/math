import IU881RowEdges
/-! Shift a whole internally coded vector. This takes a join of degrees
and makes no simultaneous choice of representatives of an input vector. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}

variable {I J a b σ : M.obj}

def shiftDegree (p : Real M) (d : M.obj) :=
  pick M.empty (fun t => ∃ z : Real M, d = degree z ∧ t = degree (join p z))

theorem shiftV (a : RV A r) (b : V A f) :
    V A (fun z => shiftDegree (r z) (f z)) := by
  unfold shiftDegree
  apply V.pick (V.const _)
  apply D.exR; apply D.and
  · sets881
  · repeat' first | with_reducible apply joinV | fs881
    exact a.up.up

theorem shift_deg (p z : Real M) :
    shiftDegree p (degree z) = degree (join p z) := by
  unfold shiftDegree
  apply pick_spec ⟨z,rfl,rfl⟩
  rintro _ ⟨r,e,rfl⟩
  obtain ⟨u,v⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (v.trans (join_r _ _)),
    join_le (join_l _ _) (u.trans (join_r _ _))⟩

theorem absorb {p q : Real M} (h : TLe p q) (z : Real M) :
    shiftDegree q (degree (join p z)) = degree (join q z) := by
  rw [shift_deg]
  exact (degree_eq _ _).mpr
    ⟨join_le (join_l _ _) (join_le (h.trans (join_l _ _)) (join_r _ _)),
      join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))⟩

def shiftAt (M : Model.{u}) (b σ x j : M.obj) :=
  shiftDegree (view M (read M b j)) (read M x (read M σ j))

theorem shiftAtV (b σ : M.obj) (a : V A f) (c : V A g) :
    V A (fun z => shiftAt M b σ (f z) (g z)) :=
  shiftV (RV.view ((V.const _).rd c)) (a.rd ((V.const _).rd c))

def shiftVector (M : Model.{u}) (J b σ x : M.obj) :=
  graphOn M J (shiftAt M b σ x)

theorem shiftVectorV (J b σ : M.obj) (a : V A f) :
    V A (fun z => shiftVector M J b σ (f z)) := by
  apply vgraph (V.const _)
  exact shiftAtV b σ a.up (V.last _)

theorem shiftVector_maps (g : Maps M J I σ) (b : M.obj) (h : M.mem X (vectors M I)) :
    Maps M J (degrees M) (shiftVector M J b σ X) := by
  apply maps_graph (shiftAtV b σ (V.const _) (V.root M))
  intro j hj
  obtain ⟨z,e⟩ := (mem_degrees _).mp (((mem_vectors _ _).mp h).2 _ (g.2 _ hj))
  unfold shiftAt; rw [e,shift_deg]
  exact in_degrees _

def shiftGraph (M : Model.{u}) (I J b σ : M.obj) :=
  graphOn M (vectors M I) (shiftVector M J b σ)

theorem shift_maps (g : Maps M J I σ) (b : M.obj) :
    Maps M (vectors M I) (vectors M J) (shiftGraph M I J b σ) :=
  maps_graph (shiftVectorV _ _ _ (V.root M))
    (fun _ h => (mem_vectors _ _).mpr (shiftVector_maps g b h))

theorem shift_rel {x y : Real M} (g : Maps M J I σ)
    (h : ∀ j, M.mem j J → TLe (view M (read M a (read M σ j))) (view M (read M b j)))
    (e : related (rowEdges M J σ) x y) :
    read M (shiftGraph M I J b σ) (vector M I a x) = vector M J b y := by
  unfold shiftGraph
  rw [rd_graph (shiftVectorV J b σ (V.root M)) (vector_in _ _ _)]
  refine maps_ext (shiftVector_maps g _ (vector_in _ _ _)) (vector_maps _ _ _) ?_
  intro j hj
  unfold shiftVector
  rw [rd_graph (shiftAtV b σ (V.const _) (V.root M)) hj,shiftAt,
    vector_get _ _ (g.2 _ hj),vector_get _ _ hj,row_related e _ hj,absorb (h _ hj)]

end IU881.Shift
