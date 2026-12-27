import D8111InnerBoard

/-! One internal real indexes payoff codes for every dyadic board,
with all the evaluation graphs collected by Replacement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def BoardName (M : Model.{u}) (F : M.obj) (i : N M) (r : Real M) :=
  Well r ∧ ∀ z, Stops M F (lo i) (hi i) (val M (firstObj M z)) (val M (secondObj M z)) ↔
    eval (playBasis M) r ((playBasis M).norm z)
theorem boardNameD (M : Model.{u}) (F : M.obj) : ChoiceDef M (BoardName M F) := by
  intro Γ A i r n d
  apply D.and (wellD d)
  apply D.all
  let z := V.last A
  exact (stopsD F n.lo.up n.hi.up (FnV.rd (fstD z)) (FnV.rd (sndD z))).iff
    (evalD _ d.up ((playBasis M).normD z))

variable {F W : M.obj} {k₀ a₀ : N M}
theorem stops_iff (h : Board M F k₀ a₀ W) (p : Plays M) :
    WinSet M W p ↔ Stops M F k₀ a₀ p.1.val p.2.val :=
  (h.2 _ _ p.1.2 p.2.2).trans (and_congr_right fun _ =>
    ⟨fun z r m => not_not.mp fun t => z ⟨r,m,t⟩,fun g ⟨r,m,t⟩ => t (g r m)⟩)

theorem names_board (dc : DC M) (b : BorelIncidence M F) (t : Sections M F) (i : N M) :
    ∃ r, BoardName M F i r := by
  obtain ⟨W,d,e⟩ := payoff_codes dc F b t (lo i) (hi i)
  obtain ⟨r,a,g⟩ := (coded_iff_evaluation _ _).mpr e
  exact ⟨r,a,fun z => (stops_iff d (playAt M z)).symm.trans (g (playAt M z))⟩

theorem BoardName.reads {r : Real M} (h : BoardName M F (cp k₀ a₀) r)
    (w : Board M F k₀ a₀ W) : IU8111DC.Reads r (WinSet M W) := by
  refine ⟨h.1,fun p => (stops_iff w p).trans ?_⟩
  have d := h.2 (addr p)
  change Stops M F (lo (cp k₀ a₀)) (hi (cp k₀ a₀))
    (playAt M ((plays M).addr p)).1.val (playAt M ((plays M).addr p)).2.val ↔
    eval (playBasis M) r ((playBasis M).norm ((plays M).addr p)) at d
  rw [lo_cp,hi_cp,play_fix] at d
  exact d.trans (Iff.of_eq (congrArg (eval (playBasis M) r) ((playBasis M).fix p)))

def BoardSequence (M : Model.{u}) (F : M.obj) (p : Real M) (G H : M.obj) :=
  ExactSeq M H ∧
  (∀ i j, Mark p i j ↔ M.mem j.v (entry M G i).v) ∧
  (∀ i : N M, BoardName M F i (entry M G i) ∧
    Evaluation (playBasis M) (entry M G i) (read M H i.v)) ∧
  ∀ k a, (∃ W, Board M F k a W) ∧ ∀ W, Board M F k a W →
    IU8111DC.Reads (entry M G (cp k a)) (WinSet M W) ∧
    ∀ x, (plays M).test (read M (read M H (cp k a).v) (nilW M).v) x ↔ WinSet M W x

theorem simultaneous_boards (dc : DC M) (b : BorelIncidence M F) (t : Sections M F) :
    ∃ p G H, BoardSequence M F p G H := by
  obtain ⟨G,g⟩ := selectReal (dc_choice dc) (boardNameD M F) (names_board dc b t)
  obtain ⟨H,d,v⟩ := values_sequence (playBasis M) (F:=entry M G)
    (fun n => entryD (V.const _) n) (fun i => (g i).1)
  let n := Num.norm (V.root M)
  obtain ⟨p,m⟩ := mark_set (fun i j => M.mem j.v (entry M G i).v)
    (n.hi.v.mem (entryD (V.const G) n.lo).v)
  refine ⟨p,G,H,d,m,fun i => ⟨g i,v i⟩,fun k a => ⟨board_exists M F k a,?_⟩⟩
  intro W w
  have z := (g (cp k a)).reads w
  refine ⟨z,fun x => ?_⟩
  rw [value_eq _ _ (g (cp k a)).1 (v (cp k a)),column_test]
  exact (z.2 x).symm

/-- The scoped ZF+DC endpoint for §8.11.1. No hypothesis of
determinacy, projection, or existence of an inner model. -/
theorem projection_scope_8_11_1 (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    (plays M).Borel (Escape M F) ∧
    (∃ p G H, BoardSequence M F p G H) ∧
    ∀ k a W, Board M F k a W →
      (plays M).Borel (WinSet M W) ∧ HasEvaluation (playBasis M) (WinSet M W) ∧
      (∀ side s, Inside s → HasEvaluation (playBasis M) (counter W side s)) := by
  refine ⟨escape_borel dc F b t,simultaneous_boards dc b t,fun _ _ W w => ?_⟩
  have j := payoff_borel dc F b t w
  exact ⟨j,(plays_codes dc _).mp j,fun side _ u => counter_code dc j side u⟩

end IU8111DC
