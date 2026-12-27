import IU881ScaleRails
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
open IU222FO.CertifiedRecoding

def markedTest (X E : M.obj) := TapeMeet M X (obsPull M d.G d.B E)

theorem markedTest_borel (x : M.mem X (ActualBorel M)) (e : M.mem E (ActualBorel M)) :
    M.mem (markedTest d X E) (ActualBorel M) := borel_meet x (pull_borel d.e e)

theorem marked_layer (X : M.obj) (e : M.mem E (ActualBorel M)) (p : CutRails M P) (m i : N M) :
    railPiece (onTape d P) (markedTest d X E) m i = markedTest d X (railPiece P E m i) := by
  rw [markedTest,markedTest,← onTape_layer d p e]
  exact meet_assoc _ _ _

theorem marked_layer_read (ad : AD M) (x : M.mem X (ActualBorel M)) (e : M.mem E (ActualBorel M))
    (p : CutRails M P) (m i : N M) :
    read M d.μ (railPiece (onTape d P) (markedTest d X E) m i) =
      railIntegral (kernelSection d X) (observedMass d) (railPiece P E m i) := by
  rw [marked_layer d X e p]
  exact (observation_tested_event d ad (rail_piece p e m i) x).1.symm

/-- The finite raw sum uses the actual intersection with X at every layer. -/
theorem marked_transport_mesh (ad : AD M) (x : M.mem X (ActualBorel M)) (e : M.mem E (ActualBorel M))
    (p : UnitRail M P) (m : N M) :
    M.sub (railSum (onTape d P) d.μ (markedTest d X E) m)
      (railIntegral (fun z => CutMul M (kernelSection d X z) (P z)) (observedMass d) E) ∧
    M.sub (railIntegral (fun z => CutMul M (kernelSection d X z) (P z)) (observedMass d) E)
      (CutAdd M (railSum (onTape d P) d.μ (markedTest d X E) m)
        (CutMul M (mesh m) (read M d.μ (markedTest d X E)))) := by
  have g := section_unit d (kernel_at_data d ad) x
  have l := observed_finite d
  have v := markedTest_borel d x e
  have t := railPartial (p.tape d).r (fair_law d.m) v m
  have a := rail_acc (p.tape d).r (fair_law d.m) v m
  have u := layers_acc p.r (rail_finite (g.mul p) l) e m
  have r (i : N M) (y : i < pow m) := rail_scale_bounds g (g.mul p) l (rail_piece p.r e m i)
    (grid_mem m i) (grid_mem m (S i)) (grid_le_one m (Sle.mpr y)) (fun z h => by
      obtain ⟨j,k⟩ := rail_round p.r m i h
      rw [cutMul_comm (g.r.cut z) (p.r.cut z)]
      exact ⟨mulRight (grid_mem _ _) (p.r.cut z) (g.r.cut z) j,
        mulRight (p.r.cut z) (grid_mem _ _) (g.r.cut z) k⟩)
  have lo := acc_prefix t u (pow m) (fun i y => by
    rw [railWeight,marked_layer_read d ad x e p.r]
    exact (r i y).1)
  have hi := acc_prefix u (accAdd t (accScale a (mesh_mem m))) (pow m) (fun i y => by
    rw [railWeight,← mulSum (grid_mem m i) (mesh_mem m) (a.term i),← grid_step,
      marked_layer_read d ad x e p.r]
    exact (r i y).2)
  rw [rail_complete p.r p.b] at lo hi
  rw [rail_complete (p.tape d).r (p.tape d).b] at hi
  exact ⟨lo,hi⟩

theorem marked_transport (ad : AD M) (x : M.mem X (ActualBorel M)) (e : M.mem E (ActualBorel M))
    (p : UnitRail M P) :
    railIntegral (onTape d P) d.μ (markedTest d X E) =
      railIntegral (fun z => CutMul M (kernelSection d X z) (P z)) (observedMass d) E :=
  (rail_convergence (p.tape d).r (fair_law d.m) (markedTest_borel d x e)
    (rail_cut ((section_unit d (kernel_at_data d ad) x).mul p).r (observed_finite d) e)
    (marked_transport_mesh d ad x e p)).2

theorem flip_unweighted (ad : AD M) (n a j : N M) (e : M.mem E (ActualBorel M)) :
    railIntegral (onTape d (flipPosterior d n a j)) d.μ (historyEvent d a E) =
      read M d.μ (markedTest d (marked M a (indexClass d n j)) E) :=
  (marked_transport d ad (prefix_borel a) e (posterior_unit d ad n a j)).trans
    (flip_tested_posterior d ad n a j e)

end IU881.Freeze
