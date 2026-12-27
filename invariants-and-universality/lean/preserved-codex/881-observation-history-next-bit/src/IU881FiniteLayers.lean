import IU881LayerRefinement
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

variable {W : Real M → M.obj}

def layerGraph (W : Real M → M.obj) (E : M.obj) (m : N M) :=
  graphOn M (pow m).v (fun t => railPiece W E m (asN M t))

theorem layer_graph (c : CutRails M W) (h : M.mem E (ActualBorel M)) (m : N M) :
    Maps M (pow m).v (ActualBorel M) (layerGraph W E m) ∧
    ∀ i : N M, i < pow m → read M (layerGraph W E m) i.v = railPiece W E m i := by
  have v := railPieceV c E (Num.const m) (Num.norm (V.root M))
  refine ⟨maps_graph v (fun _ _ => rail_piece c h _ _),fun i k => ?_⟩
  rw [layerGraph,rd_graph v (show M.mem i.v (pow m).v from k),asN_v]

theorem nested_rail (c : CutRails M W) (m i j : N M) :
    i ≤ j → M.sub (railUpper W m j) (railUpper W m i) := by
  apply D.ind (r:=fun k => i ≤ k → M.sub (railUpper W m k) (railUpper W m i)) _ _ _ j
  · have k := Num.norm (V.root M)
    exact ((Num.const i).le k).imp (dsub (railUpperV c (Num.const _) k) (V.const _))
  · rintro (rfl|l)
    · exact subId _
    exact (lt0 i l).elim
  intro k ih l
  rcases l with rfl|v
  · exact subId _
  exact subChain (rail_down c m k) (ih (ltS.mp v))

theorem rail_disjoint (c : CutRails M W) (E : M.obj) (m i j : N M) (l : i < j) (t : M.obj)
    (a : M.mem t (railPiece W E m i)) (b : M.mem t (railPiece W E m j)) : False :=
  ((clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp a).2).2
    (nested_rail c m _ _ (Sle.mpr l) t ((clopenDiff_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp b).2).1)

theorem layer_unique (c : CutRails M W) (s : ∀ x, M.sub (W x) (CutOne M)) (h : M.mem E (ActualBorel M))
    (m : N M) (x : Real M) (u : M.mem x.v E) :
    ∃! i : N M, i < pow m ∧ M.mem x.v (read M (layerGraph W E m) i.v) ∧
      M.sub (gridCut m i) (W x) ∧ M.sub (W x) (CutAdd M (gridCut m i) (mesh m)) := by
  obtain ⟨j,b,z⟩ := Machine.least (P:=fun i => ¬ M.mem x.v (railUpper W m i))
    ((V.const x.v).mem (railUpperV c (Num.const m) (Num.norm (V.root M)))).neg
    ⟨pow m,by rw [rail_end c s]; exact M.empty_spec _⟩
  rcases casesN j with rfl|⟨i,rfl⟩
  · rw [rail_start] at b
    exact (b ((M.power_spec _ _).mpr x.sub)).elim
  have l : S i ≤ pow m := (split_lt (pow m) (S i)).resolve_left
    (fun r => z _ r (by change ¬ M.mem x.v (railUpper W m (pow m)); rw [rail_end c s]; exact M.empty_spec _))
  have k := Sle.mp l
  have y : M.mem x.v (railPiece W E m i) :=
    (tapeMeet_spec _ _ _).mpr ⟨u,(clopenDiff_spec _ _ _).mpr
      ⟨Classical.byContradiction (z i (next i)),b⟩⟩
  have p := rail_round c m i y
  rw [grid_step] at p
  refine ⟨i,⟨k,?_,p⟩,?_⟩
  · rwa [(layer_graph c h m).2 _ k]
  rintro j ⟨v,w,_⟩
  rw [(layer_graph c h m).2 _ v] at w
  rcases total j i with (o|o)|o
  · exact o
  · exact (rail_disjoint c E m _ _ o _ w y).elim
  exact (rail_disjoint c E m _ _ o _ y w).elim

def codedLayers (W : Real M → M.obj) (μ E : M.obj) :=
  Increasing M (wordGraph M (railSum W μ E)) ∧
  ∀ m, Maps M (pow m).v (ActualBorel M) (layerGraph W E m) ∧
    (∀ i : N M, i < pow m → read M (layerGraph W E m) i.v = railPiece W E m i) ∧
    ∀ x : Real M, M.mem x.v E → ∃! i : N M,
      i < pow m ∧ M.mem x.v (read M (layerGraph W E m) i.v) ∧
      M.sub (gridCut m i) (W x) ∧ M.sub (W x) (CutAdd M (gridCut m i) (mesh m))

theorem coded_layers (c : CutRails M W) (s : ∀ x, M.sub (W x) (CutOne M))
    (l : FiniteCutLaw M μ) (h : M.mem E (ActualBorel M)) : codedLayers W μ E :=
  ⟨rail_increasing c l h,fun m => ⟨(layer_graph c h m).1,(layer_graph c h m).2,layer_unique c s h m⟩⟩

end IU881.Freeze
