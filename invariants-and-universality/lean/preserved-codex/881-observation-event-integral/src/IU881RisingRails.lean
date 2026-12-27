import IU881RailPull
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
variable {W P Q : Real M → M.obj}

/-- The indices, the test points and the whole order relation use the
same model. In particular the table is jointly first-order definable. -/
structure RisingRails (M : Model.{u}) (J : N M → Real M → M.obj) (W : Real M → M.obj) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {y : Γ → Real M},
    Num A i → RV A y → V A (fun t => J (i t) (y t))
  part : ∀ n, UnitRail M (J n)
  top : UnitRail M W
  inc : ∀ i j, i ≤ j → ∀ z, M.sub (J i z) (J j z)
  sup : ∀ z t, M.mem t (W z) ↔ ∃ i, M.mem t (J i z)

variable {J : N M → Real M → M.obj}

def riseRow (J : N M → Real M → M.obj) (z : Real M) := wordGraph M (fun i => J i z)

def riseTable (J : N M → Real M → M.obj) :=
  graphOn M (IU882.C M) (fun t => riseRow J (view M t))

theorem rise_row (c : RisingRails M J W) (z : Real M) :
    wordTable M (NumberCuts M) (fun i => J i z) :=
  word_table (c.code (Num.norm (V.root M)) (RV.view (V.const z.v)) |>.congr
    (fun t => by rw [view_eq])) (fun i => (c.part i).r.cut _)

theorem rise_graph (c : RisingRails M J W) :
    Maps M (IU882.C M) (MapSpace M M.omega (NumberCuts M)) (riseTable J) ∧
    ∀ z : Real M, (∀ n : N M, read M (read M (riseTable J) z.v) n.v = J n z) ∧
      Increasing M (read M (riseTable J) z.v) ∧
      CutSup M (NumberCuts M) (read M (riseTable J) z.v) (W z) := by
  have v : V (base M) (fun t => riseRow J (view M t)) :=
    vgraph (V.const _) (c.code (Num.norm (V.last _)) (RV.view (V.root M)).up)
  refine ⟨maps_graph v (fun _ _ => (mapSpace_spec _ _ _).mpr (rise_row c _).1),?_⟩
  intro z
  rw [riseTable,rd_graph v (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),view_eq,
    riseRow]
  have r := (rise_row c z).2
  refine ⟨r,fun i j l => ?_,c.top.r.cut z,fun i => ?_,fun U _ h t e => ?_⟩
  · rw [r,r]; exact c.inc i j l z
  · rw [r]; exact fun t e => (c.sup z t).mpr ⟨i,e⟩
  obtain ⟨i,w⟩ := (c.sup z t).mp e
  exact h i t (by rwa [r])

def riseGood (J : N M → Real M → M.obj) (W : Real M → M.obj) (m n : N M) :=
  tapeSet M (fun z => M.sub (W z) (CutAdd M (J n z) (mesh m)))

theorem rise_test (c : RisingRails M J W) (m n : N M) :
    BTest M (fun z => M.sub (W z) (CutAdd M (J n z) (mesh m))) :=
  c.top.r.sub ((c.part n).r.add (fixedRails (mesh_mem m)))

theorem rise_good_mem (c : RisingRails M J W) (m n : N M) (z : Real M) :
    M.mem z.v (riseGood J W m n) ↔ M.sub (W z) (CutAdd M (J n z) (mesh m)) :=
  tapeSet_real (rise_test c m n).code z

theorem rise_goodV (c : RisingRails M J W) (m : N M) (v : Num A i) :
    V A (fun t => riseGood J W m (i t)) :=
  vcut (V.const _) (dsub (c.top.r.code (RV.view (V.last _)))
    (vCutOp false (c.code v.up (RV.view (V.last _))) (V.const _)))

theorem rise_good_cover (c : RisingRails M J W) (m : N M) (z : Real M) :
    ∃ i, M.mem z.v (riseGood J W m i) := by
  obtain ⟨r,_,s⟩ := (rise_graph c).2 z
  have a := c.top.r.cut z
  apply Classical.byContradiction
  intro h
  apply cut_not_absorb_positive a (c.top.b z) (dyQ m 0)
  apply add_union_bound (mesh_mem m) a (fun i => by rw [r]; exact (c.part i).r.cut z) s
  intro i
  rw [r]
  exact (cut_comparable a (cutAdd_mem ((c.part i).r.cut z) (mesh_mem m))).resolve_left
    (fun v => h ⟨i,(rise_good_mem c m i z).mpr v⟩)

theorem rise_good_chain (c : RisingRails M J W) (m : N M) {i j : N M} (k : i ≤ j) :
    M.sub (riseGood J W m i) (riseGood J W m j) := by
  intro t h
  obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (rise_test c m i).borel).1 _ h)
  apply (rise_good_mem c m j z).mpr
  exact subChain ((rise_good_mem c m i z).mp h)
    (cut_add_mono ((c.part i).r.cut z) (mesh_mem m) ((c.part j).r.cut z)
      (mesh_mem m) (c.inc i j k z) (subId _))

end IU881.Freeze
