import IU881LayerSums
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

variable {W J : Real M → M.obj}

theorem next_sum_bounds (r : ∀ a, borelReadback (atWord d a)) (h : Level n a)
    (k : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M)) (m : N M) :
    M.sub (railSum (nextCut d a b) (aMeasure M d.G d.B d.μ a) E m) (historyMass d (extend a b) E) ∧
    M.sub (historyMass d (extend a b) E)
      (CutAdd M (railSum (nextCut d a b) (aMeasure M d.G d.B d.μ a) E m)
        (CutMul M (mesh m) (historyMass d a E))) := by
  rw [historyMass_eq d _ u,historyMass_eq d _ u]
  have c := next_rails d a b
  apply rail_sum_bounds c (next_bound d a b) (aMeasure_law d.m d.e a)
    (aMeasure_law d.m d.e (extend a b)) u m
  intro i l
  have v := rail_piece c u m i
  have t := weighted_test d r h k v (grid_mem m i) (grid_le_one m (Or.inr l))
    (grid_mem m (S i)) (grid_le_one m (Sle.mpr l)) (fun _ g => rail_round c m i g)
  rw [historyMass_eq d _ v,historyMass_eq d _ v] at t
  exact t

theorem rail_upper_congr (c : CutRails M W) (g : CutRails M J)
    (x y : Real M) (e : W x = J y) (m i : N M) :
    M.mem x.v (railUpper W m i) ↔ M.mem y.v (railUpper J m i) := by
  rcases casesN i with rfl|⟨i,rfl⟩
  · rw [rail_start,rail_start]
    exact iff_of_true ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr y.sub)
  rw [rail_next c,rail_next g,e]

theorem piece_transport (a : N M) (c : CutRails M W) (g : CutRails M J)
    (e : ∀ x : Real M, InCyl x a → W x = J (observes d x)) (u : M.mem E (ActualBorel M)) (m i : N M) :
    railPiece W (historyEvent d a E) m i = historyEvent d a (railPiece J E m i) := by
  have v := rail_piece c (history_borel d a u) m i
  have z := history_borel d a (rail_piece g u m i)
  apply M.ext
  intro t
  by_cases q : M.mem t (IU882.C M)
  · obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp q
    rw [railPiece,tapeMeet_spec,history_mem,history_mem,railPiece,tapeMeet_spec,
      clopenDiff_spec,clopenDiff_spec,and_assoc]
    apply and_congr_right
    intro a'
    rw [rail_upper_congr c g x _ (e x a') m i,rail_upper_congr c g x _ (e x a') m (S i)]
  exact iff_of_false (fun h => q (((actualBorel_spec _).mp v).1 _ h))
    (fun h => q (((actualBorel_spec _).mp z).1 _ h))

theorem sum_transport (a : N M) (c : CutRails M W) (g : CutRails M J)
    (e : ∀ x : Real M, InCyl x a → W x = J (observes d x)) (u : M.mem E (ActualBorel M)) (m : N M) :
    railSum W d.μ (historyEvent d a E) m = railSum J (aMeasure M d.G d.B d.μ a) E m := by
  have r := rail_weights c (fair_law d.m) (history_borel d a u) m
  have s := rail_weights g (aMeasure_law d.m d.e a) u m
  apply accEq (accSum r.1 r.2) (accSum s.1 s.2) _ (pow m)
  intro i
  rw [railWeight,railWeight,piece_transport d a c g e u,aMeasure_read _ _ _ _ (rail_piece g u m i)]
  rfl

theorem input_sum_bounds (r : ∀ a, borelReadback (atWord d a)) (h : Level n a)
    (k : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M)) (c : CutRails M W)
    (e : ∀ x : Real M, InCyl x a → W x = nextCut d a b (observes d x)) (m : N M) :
    M.sub (railSum W d.μ (historyEvent d a E) m) (historyMass d (extend a b) E) ∧
    M.sub (historyMass d (extend a b) E)
      (CutAdd M (railSum W d.μ (historyEvent d a E) m) (CutMul M (mesh m) (historyMass d a E))) := by
  rw [sum_transport d a c (next_rails d a b) e u]
  exact next_sum_bounds d r h k u m

end IU881.Freeze
