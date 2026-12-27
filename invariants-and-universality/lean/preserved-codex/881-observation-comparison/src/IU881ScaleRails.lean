import IU881ObservationFlip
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

theorem UnitRail.mul (p : UnitRail M P) (q : UnitRail M Q) :
    UnitRail M (fun z => CutMul M (P z) (Q z)) :=
  ⟨p.r.mul q.r,fun z => subChain (weakMul (p.r.cut z) (q.r.cut z) (q.b z)) (p.b z)⟩

theorem UnitRail.tape (p : UnitRail M P) (d : HistoryData M) : UnitRail M (onTape d P) :=
  ⟨onTape_rails d p.r,fun z => p.b (observes d z)⟩

/-- Integrate a two-sided comparison to a scalar multiple of a rail.
The upper endpoint incurs one mesh error times the mass of the entire set. -/
theorem rail_scale_bounds (p : UnitRail M P) (q : UnitRail M Q)
    (l : FiniteCutLaw M μ) (e : M.mem E (ActualBorel M))
    (a : M.mem L (NumberCuts M)) (b : M.mem R (NumberCuts M)) (s : M.sub R (CutOne M))
    (h : ∀ z : Real M, M.mem z.v E →
      M.sub (CutMul M L (P z)) (Q z) ∧ M.sub (Q z) (CutMul M R (P z))) :
    M.sub (CutMul M L (railIntegral P μ E)) (railIntegral Q μ E) ∧
    M.sub (railIntegral Q μ E) (CutMul M R (railIntegral P μ E)) := by
  have v := rail_cut p.r l e
  have w := rail_cut q.r l e
  have f (m : N M) (i : N M) :
      M.sub (CutMul M L (railWeight P μ E m i)) (railIntegral Q μ (railPiece P E m i)) ∧
      M.sub (railIntegral Q μ (railPiece P E m i))
        (CutAdd M (CutMul M R (railWeight P μ E m i))
          (CutMul M (mesh m) (read M μ (railPiece P E m i)))) := by
    have u := rail_piece p.r e m i
    have c := l.1.2 _ u
    have t := grid_mem m i
    have y := grid_mem m (S i)
    have k := mesh_mem m
    have r := rail_between q l u (cutMul_mem a t) (cutMul_mem b y) (fun z x => by
      have j := h z ((tapeMeet_spec _ _ _).mp x).1
      have g := rail_round p.r m i x
      exact ⟨subChain (cut_left_scale_mono a t (p.r.cut z) g.1) j.1,
        subChain j.2 (cut_left_scale_mono b (p.r.cut z) y g.2)⟩)
    rw [grid_step,cut_left_distrib b t k,mulSum (cutMul_mem b t) (cutMul_mem b k) c,
      cut_mul_assoc a t c,cut_mul_assoc b t c] at r
    have u' := weakMul k b s
    rw [cutMul_comm k b] at u'
    exact ⟨r.1,subChain r.2 (cut_add_mono (cutMul_mem b (cutMul_mem t c))
      (cutMul_mem (cutMul_mem b k) c) (cutMul_mem b (cutMul_mem t c)) (cutMul_mem k c)
      (subId _) (mulRight (cutMul_mem b k) k c u'))⟩
  constructor
  · intro x hx
    have r := qCode_read (((numerical_cut_spec _).mp (cutMul_mem a v)).1 _ hx)
    rw [← r] at hx ⊢
    suffices f : ∀ r : QPos M, cutHas (CutMul M L (railIntegral P μ E)) r → cutHas (railIntegral Q μ E) r from f _ hx
    intro r t
    obtain ⟨j,k,g,o,i⟩ := (cutMul_has a v r).mp t
    obtain ⟨m,u⟩ := (rail_integral_mem p.r l e _).mp o
    have z := accLe (accScale (railPartial p.r l e m) a)
      (layers_acc p.r (rail_finite q l) e m) (fun i => (f m i).1) (pow m)
    rw [rail_complete p.r p.b] at z
    exact z _ ((cutMul_has a (railSum_cut p.r l e m) r).mpr ⟨j,k,g,u,i⟩)
  apply mesh_close w (cutMul_mem b v)
  intro m
  have k := mesh_mem m
  have t := accLe (layers_acc p.r (rail_finite q l) e m)
    (accAdd (accScale (railPartial p.r l e m) b) (accScale (rail_acc p.r l e m) k))
    (fun i => (f m i).2) (pow m)
  rw [rail_complete p.r p.b] at t
  exact subChain t (cut_add_mono (cutMul_mem b (railSum_cut p.r l e m))
    (cutMul_mem k (l.1.2 _ e)) (cutMul_mem b v) k
    (cut_left_scale_mono b (railSum_cut p.r l e m) v (rail_part_le p.r l e m))
    (weakMul k (l.1.2 _ e) (l.2.2.1 _ e)))

end IU881.Freeze
