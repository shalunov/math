import IU881WeightedLayers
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

theorem mesh_late (q : QPos M) (m : N M) (h : q.den ≤ m) :
    M.sub (mesh m) (RationalCut M q) := by
  apply rat_mono
  change IU862.Native.Arithmetic.times 1 q.den < IU862.Native.Arithmetic.times q.num (pow m)
  rw [one_mul]
  have l := llt h (pow_above m)
  rcases (show (1 : N M) ≤ q.num from Sle.mpr q.num_pos) with t|t
  · rw [← t,one_mul]; exact l
  have g := mul_strict_of_pos_right (pow_pos m) t
  rw [one_mul] at g
  exact trans l g

theorem rail_convergence (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (v : M.mem Z (NumberCuts M))
    (h : ∀ m, M.sub (railSum W μ E m) Z ∧
      M.sub Z (CutAdd M (railSum W μ E m) (CutMul M (mesh m) (read M μ E)))) :
    tendsToCut M (railSum W μ E) Z ∧ railIntegral W μ E = Z := by
  have s := rail_sums c l u
  have b (m : N M) : M.mem (railSum W μ E m) (NumberCuts M) := by
    rw [← s.2]; exact s.1.2 _ m.ok
  have w := l.1.2 _ u
  have k (m) := subChain (h m).2
    (cut_add_mono (b m) (cutMul_mem (mesh_mem m) w) (b m) (mesh_mem m) (subId _)
      (weakMul (mesh_mem m) w (l.2.2.1 _ u)))
  have t : tendsToCut M (railSum W μ E) Z := by
    constructor
    · intro q p
      obtain ⟨r,h',a⟩ := numerical_cut_round v p
      let g := qSub r q a
      refine ⟨g.den,fun m z => ?_⟩
      apply Classical.byContradiction
      intro no
      have y := cut_add_mono (b m) (mesh_mem m) (rationalCut_mem q) (rationalCut_mem g)
        (rational_not_mem (b m) no) (mesh_late g m z)
      rw [cut_add_rational,rationalCut_congr (qEq_trans (q_add_comm q g) (q_sub_add r q a))] at y
      exact qLt_irrefl r ((rationalCut_has _ _).mp (y _ (k m _ h')))
    intro q r a z
    exact ⟨0,fun m _ p => z (numerical_cut_down v ((h m).1 _ p) a)⟩
  refine ⟨t,eqSub (fun x hx => ?_) (fun x hx => ?_)⟩
  · obtain ⟨m,y⟩ := (rail_integral_mem c l u x).mp hx
    exact (h m).1 _ y
  have e := qCode_read (((numerical_cut_spec _).mp v).1 _ hx)
  have y : cutHas Z (qRead M x) := by rwa [cutHas,e]
  obtain ⟨m,p⟩ := t.1 _ y
  rw [← e]
  exact (rail_integral_mem c l u _).mpr ⟨m,p m (refl _)⟩

def pulledBit (a b : N M) (x : Real M) := nextCut d a b (observes d x)

theorem pulled_bit_rails (a b : N M) : CutRails M (pulledBit d a b) := by
  have c := next_rails d a b
  refine ⟨fun v => c.code (observationV _ _ v),fun _ => c.cut _,fun q => ?_⟩
  have u := pull_borel d.e (c.test q)
  rw [event_congr (P:=fun x => cutHas (pulledBit d a b x) q)
    (fun v => (V.const _).mem (c.code (observationV _ _ v))) u (fun x => by
      rw [pull_mem,view_eq,tapeSet_real (c.has q).code,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub)]
      rfl)]
  exact u

def bitIntegralTest (W : Real M → M.obj) (a b : N M) (E : M.obj) :=
  wordTable M (NumberCuts M) (railSum W d.μ (historyEvent d a E)) ∧
  (∀ m, M.sub (railSum W d.μ (historyEvent d a E) m) (historyMass d (extend a b) E) ∧
    M.sub (historyMass d (extend a b) E)
      (CutAdd M (railSum W d.μ (historyEvent d a E) m) (CutMul M (mesh m) (historyMass d a E)))) ∧
  tendsToCut M (railSum W d.μ (historyEvent d a E)) (historyMass d (extend a b) E) ∧
  railIntegral W d.μ (historyEvent d a E) = historyMass d (extend a b) E

theorem next_integral (r : ∀ a, borelReadback (atWord d a)) (h : Level n a)
    (k : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M)) (c : CutRails M W)
    (e : ∀ x : Real M, InCyl x a → W x = nextCut d a b (observes d x)) :
    bitIntegralTest d W a b E := by
  have t := input_sum_bounds d r h k u c e
  have f := fair_law d.m
  have v := history_borel d a u
  exact ⟨rail_sums c f v,t,rail_convergence c f v (f.1.2 _ (history_borel d (extend a b) u)) t⟩

theorem fixed_history_integral (r : ∀ a, borelReadback (atWord d a)) (h : Level n a)
    (k : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M)) :
    bitIntegralTest d (pulledBit d a b) a b E :=
  next_integral d r h k u (pulled_bit_rails d a b) (fun _ _ => rfl)

theorem actual_history_integral (r : ∀ a, borelReadback (atWord d a)) (h : Level n a)
    (k : b = 0 ∨ b = 1) (u : M.mem E (ActualBorel M)) :
    bitIntegralTest d (realised d n b) a b E := by
  apply next_integral d r h k u (realised_rails d n b)
  intro x t
  rw [realised,← (canonical_word h x).mp t]

end IU881.Freeze
