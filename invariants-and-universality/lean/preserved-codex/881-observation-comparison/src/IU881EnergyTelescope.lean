import IU881EnergyHistory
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

theorem additive_marked_fork {J : M.obj → M.obj} (l : FiniteAdd M J)
    (t : M.mem X (ActualBorel M)) (h : Level k a) :
    J (marked M a X) = CutAdd M (J (marked M (extend a 0) X)) (J (marked M (extend a 1) X)) := by
  rw [(mark_fork h X).1]
  exact l.add (marked_borel _ t) (marked_borel _ t) (mark_fork h X).2.1

/-- Internal backwards induction through k levels, including nonstandard k. -/
theorem assemble_level {J H : M.obj → M.obj} (l : FiniteAdd M J) (r : FiniteAdd M H)
    (t : M.mem X (ActualBorel M)) (k : N M)
    (h : ∀ a, Level k a → J (marked M a X) = H (marked M a X)) : J X = H X := by
  have f (i : N M) : ∀ n a, plus n i = k → Level n a → J (marked M a X) = H (marked M a X) := by
    apply D.ind (r:=fun i => ∀ n a, plus n i = k → Level n a →
      J (marked M a X) = H (marked M a X)) _ _ _ i
    · apply D.allN
      apply D.allN
      have n := (Num.norm (V.last (base M))).up
      have a := Num.norm (V.last (base M).up)
      have v := vTapeMeet (inputCellV a) (V.const X)
      exact ((n.add (Num.norm (V.root M)).up.up).eq (Num.const k)).imp
        ((levelD n a).imp ((l.code v).eq (r.code v)))
    · intro n a e u
      rw [p0] at e
      exact h a (e ▸ u)
    intro i ih n a e u
    have y : plus (S n) i = k := by rw [sp,← ps,e]
    rw [additive_marked_fork l t u,additive_marked_fork r t u,
      ih _ _ y (child u (.inl rfl)),ih _ _ y (child u (.inr rfl))]
  have g := f k 0 (emptyWord M) (zp k) ⟨zeroTape M,rfl⟩
  rwa [marked,emptyWord,inputCell_eq,tapeCylinder_zero,meet_sym,meet_top t] at g

def energyDomain := obsPull M d.G d.B (kernelNames d)

theorem energy_domain (ad : AD M) :
    M.mem (energyDomain d) (ActualBorel M) ∧ read M d.μ (energyDomain d) = CutOne M :=
  ⟨pull_borel d.e (names_borel d),(kernel_at_data d ad).2.2.2.2.1⟩

def costMean (n j k : N M) := railIntegral (costPath d n j k) d.μ (energyDomain d)
def momentMean (n j k : N M) := railIntegral (momentPath d n j k) d.μ (energyDomain d)

theorem energy_step (ad : AD M) (n j k : N M) :
    CutAdd M (costMean d n j k) (momentMean d n j k) = momentMean d n j (S k) := by
  have p (k) := rail_finite (moment_path_unit d ad n j k) (fair_law d.m)
  have q := rail_finite (cost_path_unit d ad n j k) (fair_law d.m)
  exact assemble_level (finite_pair q (p k)) (p (S k)) (energy_domain d ad).1 k
    (fun _ h => energy_history d ad n j h (names_borel d) (subId _))

theorem mean_table {J : N M → Real M → M.obj} (c : RailBank M J) (p : ∀ k, UnitRail M (J k))
    (l : FiniteCutLaw M μ) (x : M.mem X (ActualBorel M)) :
    wordTable M (NumberCuts M) (fun k => railIntegral (J k) μ X) :=
  word_table (railIntegralV (H:=fun t => J (asN M t)) μ (V.const X)
    (c (Num.norm (V.root M)).up.up.up (RV.view (V.last _)))) (fun k => rail_cut (p k).r l x)

theorem cost_table (ad : AD M) (n j : N M) : wordTable M (NumberCuts M) (costMean d n j) :=
  mean_table (J:=costPath d n j) (cost_path_code d n j) (cost_path_unit d ad n j)
    (fair_law d.m) (energy_domain d ad).1

theorem moment_table (ad : AD M) (n j : N M) : wordTable M (NumberCuts M) (momentMean d n j) :=
  mean_table (J:=momentPath d n j) (moment_path_code d n j) (moment_path_unit d ad n j)
    (fair_law d.m) (energy_domain d ad).1

theorem energy_telescope (ad : AD M) (n j k : N M) :
    CutAdd M (SumTo M (wordGraph M (costMean d n j)) k) (momentMean d n j 0) = momentMean d n j k := by
  let F := wordGraph M (costMean d n j)
  have c := cost_table d ad n j
  have p := moment_table d ad n j
  have z : M.mem (momentMean d n j 0) (NumberCuts M) := by
    rw [← p.2]; exact p.1.2 _ (N.ok _)
  apply D.ind (r:=fun i => CutAdd M (SumTo M F i) (momentMean d n j 0) = momentMean d n j i) _ _ _ k
  · have i := Num.norm (V.root M)
    have a := vCutOp false (vSumTo (V.const F) i) (V.const (momentMean d n j 0))
    exact (a.eq ((V.const (wordGraph M (momentMean d n j))).rd i.v)).congr (fun t => by rw [p.2])
  · rw [sumTo_zero c.1,cutAdd_comm (numerical_zero M) z,cut_add_zero z]
  intro k ih
  have t := c.1.2 _ k.ok
  unfold F at *
  rw [sumTo_succ c.1,cutAdd_comm (sumTo_mem c.1 k) t,cut_add_assoc t (sumTo_mem c.1 k) z,
    ih,c.2,energy_step d ad]

theorem total_energy_bound (ad : AD M) (n j : N M) :
    M.sub (CountableCutSum M (wordGraph M (costMean d n j))) (CutOne M) := by
  have p := moment_table d ad n j
  have z : M.mem (momentMean d n j 0) (NumberCuts M) := by
    rw [← p.2]; exact p.1.2 _ (N.ok _)
  intro t v
  obtain ⟨k,h⟩ := (countableCutSum_has _ _).mp v
  have l := cut_add_increasing (sumTo_mem (cost_table d ad n j).1 k) z
  rw [energy_telescope d ad] at l
  exact (fair_law d.m).2.2.1 _ (energy_domain d ad).1 _
    (rail_dom (moment_path_unit d ad n j k) (fair_law d.m) (energy_domain d ad).1 _ (l _ h))

end IU881.Freeze
