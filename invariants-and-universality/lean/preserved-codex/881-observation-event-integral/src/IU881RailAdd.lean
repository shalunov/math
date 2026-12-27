import IU881RailMesh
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

theorem rail_cell_pair (p : UnitRail M P) (q : UnitRail M Q) (c : UnitRail M W)
    (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (e : ∀ z, W z = CutAdd M (P z) (Q z)) (m i j : N M)
    (h : ∀ z : Real M, M.mem z.v E →
      (M.sub (gridCut (S m) i) (P z) ∧ M.sub (P z) (gridCut (S m) (S i))) ∧
      (M.sub (gridCut (S m) j) (Q z) ∧ M.sub (Q z) (gridCut (S m) (S j)))) :
    closeCuts M (railIntegral W μ E) (CutAdd M (railIntegral P μ E) (railIntegral Q μ E))
      (CutMul M (mesh m) (read M μ E)) := by
  have a := grid_mem (S m) i
  have b := grid_mem (S m) j
  have f := grid_mem (S m) (S i)
  have g := grid_mem (S m) (S j)
  have x := rail_between p l u a f (fun z t => (h z t).1)
  have y := rail_between q l u b g (fun z t => (h z t).2)
  have z := rail_between c l u (cutAdd_mem a b) (cutAdd_mem f g) (fun z t => by
    rw [e]
    obtain ⟨v,w⟩ := h z t
    exact ⟨cut_add_mono a b (p.r.cut z) (q.r.cut z) v.1 w.1,
      cut_add_mono (p.r.cut z) (q.r.cut z) f g v.2 w.2⟩)
  have r := l.1.2 _ u
  have s := rail_cut p.r l u
  have t := rail_cut q.r l u
  have k := mesh_mem (S m)
  have o := cutMul_mem (mesh_mem m) r
  have j1 := cut_add_mono (cutMul_mem a r) (cutMul_mem b r) s t x.1 y.1
  have j2 := cut_add_mono s t (cutMul_mem f r) (cutMul_mem g r) x.2 y.2
  rw [← mulSum a b r] at j1
  rw [← mulSum f g r] at j2
  have eq : CutMul M (CutAdd M (gridCut (S m) (S i)) (gridCut (S m) (S j))) (read M μ E) =
      CutAdd M (CutMul M (CutAdd M (gridCut (S m) i) (gridCut (S m) j)) (read M μ E))
        (CutMul M (mesh m) (read M μ E)) := by
    rw [grid_step,grid_step,cut_add_rotate_four a k b k,mesh_half,mulSum (cutAdd_mem a b) (mesh_mem m) r]
  rw [eq] at j2 z
  have v := cutMul_mem (cutAdd_mem a b) r
  exact ⟨subChain z.2 (cut_add_mono v o (cutAdd_mem s t) o j1 (subId _)),
    subChain j2 (cut_add_mono v o (rail_cut c.r l u) o z.1 (subId _))⟩

/-- Two actual dyadic partitions at half mesh, refined by intersection.
No cut subtraction or normalization of the measure is needed. -/
theorem rail_pair_mesh (p : UnitRail M P) (q : UnitRail M Q) (c : UnitRail M W)
    (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (e : ∀ z, W z = CutAdd M (P z) (Q z)) (m : N M) :
    closeCuts M (railIntegral W μ E) (CutAdd M (railIntegral P μ E) (railIntegral Q μ E))
      (CutMul M (mesh m) (read M μ E)) := by
  have a := rail_finite c l
  have b := finite_pair (rail_finite p l) (rail_finite q l)
  apply layers_close p l u a b (mesh_mem m) (S m)
  intro i
  have x := rail_piece p.r u (S m) i
  apply layers_close q l x a b (mesh_mem m) (S m)
  intro j
  apply rail_cell_pair p q c l (rail_piece q.r x (S m) j) e m i j
  intro z h
  exact ⟨rail_round p.r _ _ ((tapeMeet_spec _ _ _).mp h).1,rail_round q.r _ _ h⟩

theorem rail_add (p : UnitRail M P) (q : UnitRail M Q) (c : UnitRail M W)
    (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (e : ∀ z, W z = CutAdd M (P z) (Q z)) :
    railIntegral W μ E = CutAdd M (railIntegral P μ E) (railIntegral Q μ E) := by
  have a := rail_cut c.r l u
  have b := cutAdd_mem (rail_cut p.r l u) (rail_cut q.r l u)
  have r := l.1.2 _ u
  have step {X : M.obj} (x : M.mem X (NumberCuts M)) (m : N M) :=
    cut_add_mono x (cutMul_mem (mesh_mem m) r) x (mesh_mem m) (subId _)
      (weakMul (mesh_mem m) r (l.2.2.1 _ u))
  have k := rail_pair_mesh p q c l u e
  exact eqSub (mesh_close a b (fun m => subChain (k m).1 (step b m)))
    (mesh_close b a (fun m => subChain (k m).2 (step a m)))

theorem rail_order (c : UnitRail M W) (g : UnitRail M P)
    (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (h : ∀ z : Real M, M.mem z.v E → M.sub (W z) (P z)) :
    M.sub (railIntegral W μ E) (railIntegral P μ E) := by
  have k := rail_with_error c g l u (numerical_zero M) (fun z v => by
    rw [cut_add_zero (g.r.cut z)]
    exact h z v)
  rwa [cut_add_zero (rail_cut g.r l u)] at k

end IU881.Freeze
