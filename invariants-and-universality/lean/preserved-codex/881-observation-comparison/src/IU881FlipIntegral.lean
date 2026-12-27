import IU881BilateralDistance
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

theorem CutRails.flip (c : CutRails M W) (n : N M) :
    CutRails M (fun x => W (orbitFlip n x)) := by
  refine ⟨fun v => c.code (orbitFlip_rv n v),fun _ => c.cut _,fun q => ?_⟩
  have g := flip_borel n (c.test q)
  rw [event_congr (P:=fun x => cutHas (W (orbitFlip n x)) q)
    (fun v => (V.const _).mem (c.code (orbitFlip_rv n v))) g
    (fun x => by rw [flip_mem,tapeSet_real (c.has q).code])]
  exact g

theorem flip_integral (m : NativeFair M μ) (n : N M) (c : CutRails M W)
    (e : M.mem E (ActualBorel M)) (f : M.mem F (ActualBorel M))
    (h : ∀ x : Real M, M.mem x.v E ↔ M.mem (orbitFlip n x).v F) :
    railIntegral (fun z => W (orbitFlip n z)) μ E = railIntegral W μ F := by
  have t := c.flip n
  have y : railSum (fun z => W (orbitFlip n z)) μ E = railSum W μ F := by
    funext k
    apply accEq (railPartial t (fair_law m) e k) (railPartial c (fair_law m) f k) _ (pow k)
    intro i
    unfold railWeight
    apply congrArg (CutMul M _)
    apply orbitFlip_mass m n (rail_piece t e k i) (rail_piece c f k i)
    intro x
    rw [railPiece,railPiece,tapeMeet_spec,tapeMeet_spec,clopenDiff_spec,clopenDiff_spec,h,
      rail_upper_congr t c x (orbitFlip n x) rfl k i,rail_upper_congr t c x (orbitFlip n x) rfl k (S i)]
  rw [railIntegral,railIntegral,y]

def flipDigit (n k b : N M) :=
  if k = n then (if b = 0 then 1 else 0) else b

theorem flip_digit_valid (n k : N M) (t : b = 0 ∨ b = 1) :
    flipDigit n k b = 0 ∨ flipDigit n k b = 1 := by
  unfold flipDigit
  split
  · split <;> simp
  exact t

theorem flip_digit_bit (n k : N M) (t : b = 0 ∨ b = 1) (x : Real M) :
    b = bit x k ↔ flipDigit n k b = bit (orbitFlip n x) k := by
  rw [orbitFlip_bit,flipDigit]
  by_cases e : k = n
  · subst k
    rcases t with rfl|rfl <;> rcases two_bits x n with h|h <;> simp [h,nz,Ne.symm nz]
  rw [ite_eq_right e,ite_eq_right e]

def flippedHistory (n a : N M) (E : M.obj) :=
  marked M a (flipPull n (obsPull M d.G d.B E))

theorem flipped_history_borel (n a : N M) (e : M.mem E (ActualBorel M)) :
    M.mem (flippedHistory d n a E) (ActualBorel M) :=
  marked_borel _ (flip_borel n (pull_borel d.e e))

theorem flipped_history_mem (n a : N M) (E : M.obj) (x : Real M) :
    M.mem x.v (flippedHistory d n a E) ↔ InCyl x a ∧ M.mem (otherName d n x).v E := by
  rw [flippedHistory,marked,tapeMeet_spec,inputCell_spec,flip_mem,pull_mem,view_eq,view_eq,
    and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    and_iff_right (show M.mem (orbitFlip n x).v (IU882.C M) from (M.power_spec _ _).mpr (Real.sub _))]
  rfl

def otherPrediction (n k b : N M) (x : Real M) :=
  realised d k (flipDigit n k b) (orbitFlip n x)

theorem other_unit (n k b : N M) : UnitRail M (otherPrediction d n k b) :=
  ⟨(realised_rails d k (flipDigit n k b)).flip n,fun _ => next_bound d _ _ _⟩

/-- Relabel the outcomes at the flipped coordinate itself. The raw history
and child in the integral stay in the original, unflipped coordinates. -/
theorem other_prediction_test (ad : AD M) (n : N M) (h : Level k a)
    (t : b = 0 ∨ b = 1) (e : M.mem E (ActualBorel M)) :
    railIntegral (otherPrediction d n k b) d.μ (flippedHistory d n a E) =
      read M d.μ (flippedHistory d n (extend a b) E) := by
  obtain ⟨x,rfl⟩ := h
  have g : Level k (Cyl (orbitFlip n x) k) := ⟨orbitFlip n x,rfl⟩
  have v := flip_digit_valid n k t
  have w (z : Real M) : M.mem z.v (flippedHistory d n (Cyl x k) E) ↔
      M.mem (orbitFlip n z).v (historyEvent d (Cyl (orbitFlip n x) k) E) := by
    rw [flipped_history_mem,history_mem,flip_word_iff n]
    rfl
  unfold otherPrediction
  rw [flip_integral d.m n (realised_rails d k _) (flipped_history_borel d n _ e) (history_borel d _ e) w,
    (actual_history_integral d (data_readback d ad) g v e).2.2.2]
  symm
  apply orbitFlip_mass d.m n (flipped_history_borel d n _ e) (history_borel d _ e)
  intro z
  rw [child_event d g v,← w,flipped_history_mem,flipped_history_mem,
    next_word (n:=k) ⟨x,rfl⟩ z t,flip_digit_bit n k t z]
  tauto

end IU881.Freeze
