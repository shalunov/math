import IU881EnergyRail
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

theorem prefix_step (ad : AD M) (h : Level k a) (t : b = 0 ∨ b = 1) {z : Real M}
    (v : M.mem z.v (kernelNames d)) :
    CutMul M (prefixWeight d a z) (nextCut d a b z) = prefixWeight d (extend a b) z := by
  rw [prefix_on_names d ad v h,prefix_on_names d ad v (child h t)]
  exact next_product d ((names_mem d z).mp v).1 h t

theorem multiply_mean (ad : AD M) (h : Level k a) (p : UnitRail M P) (q : UnitRail M Q)
    {z : Real M} (v : M.mem z.v (kernelNames d)) :
    CutMul M (prefixWeight d a z) (nextMean d a P Q z) =
      CutAdd M (CutMul M (prefixWeight d (extend a 0) z) (P z))
        (CutMul M (prefixWeight d (extend a 1) z) (Q z)) := by
  have c := (prefix_unit d ad a).r.cut z
  have u := (next_rails d a 0).cut z
  have w := (next_rails d a 1).cut z
  have r := p.r.cut z
  have t := q.r.cut z
  rw [nextMean,blend,cut_left_distrib c (cutMul_mem u r) (cutMul_mem w t),
    ← cut_mul_assoc c u r,← cut_mul_assoc c w t,prefix_step d ad h (.inl rfl) v,
    prefix_step d ad h (.inr rfl) v]

theorem multiply_increment (ad : AD M) (n j : N M) (h : Level k a) {z : Real M}
    (v : M.mem z.v (kernelNames d)) :
    CutMul M (prefixWeight d a z)
      (nextMean d a (momentAt d n j (extend a 0)) (momentAt d n j (extend a 1)) z) =
      CutAdd M (CutMul M (prefixWeight d a z) (incrementCost d n j a z))
        (CutMul M (prefixWeight d a z) (momentAt d n j a z)) := by
  have c := (prefix_unit d ad a).r.cut z
  have u := (cost_unit d ad n j a).r.cut z
  have w := (moment_unit d ad n j a).r.cut z
  rw [← cut_left_distrib c u w]
  by_cases e : prefixWeight d a z = M.empty
  · have l := (next_mean_unit d a (moment_unit d ad n j (extend a 0))
      (moment_unit d ad n j (extend a 1))).r.cut z
    rw [cutMul_comm c l,cutMul_comm c (cutAdd_mem u w),e,cut_mul_zero l,cut_mul_zero (cutAdd_mem u w)]
  rw [conditional_increment d ad n j h v e]

theorem path_transport (ad : AD M) {J : N M → Real M → M.obj} (u : UnitRail M (J a))
    (c : UnitRail M (alongHistory d J k)) (h : Level k a) (e : M.mem E (ActualBorel M)) :
    railIntegral (alongHistory d J k) d.μ (historyEvent d a E) =
      railIntegral (fun z => CutMul M (prefixWeight d a z) (J a z)) (observedMass d) E := by
  refine (rail_local_eq c (u.tape d) (fair_law d.m) (history_borel d a e) ?_).trans
    (marked_transport d ad (prefix_borel a) e u)
  intro z t
  have v := (canonical_word h z).mp ((history_mem d a E z).mp t).1
  rw [alongHistory,← v]
  rfl

def costPath (n j : N M) := alongHistory d (incrementCost d n j)
def momentPath (n j : N M) := alongHistory d (momentAt d n j)

theorem cost_path_code (n j : N M) : RailBank M (costPath d n j) :=
  along_code d (J:=incrementCost d n j) (fun i v => costV d n (Num.const j) i v)

theorem moment_path_code (n j : N M) : RailBank M (momentPath d n j) :=
  fun i v => squareV (posterior_path_code d n j i v)

theorem cost_path_unit (ad : AD M) (n j k : N M) : UnitRail M (costPath d n j k) :=
  along_unit d (J:=incrementCost d n j) (fun i v => costV d n (Num.const j) i v)
    k (fun a _ => cost_unit d ad n j a)

theorem moment_path_unit (ad : AD M) (n j k : N M) : UnitRail M (momentPath d n j k) :=
  (posterior_path_unit d ad n j k).square

/-- Integrated conditional squared increment at one arbitrary history,
with all its Borel observation tests inside the common full name set. -/
theorem energy_history (ad : AD M) (n j : N M) (h : Level k a) (e : M.mem E (ActualBorel M))
    (s : M.sub E (kernelNames d)) :
    CutAdd M (railIntegral (costPath d n j k) d.μ (historyEvent d a E))
      (railIntegral (momentPath d n j k) d.μ (historyEvent d a E)) =
        railIntegral (momentPath d n j (S k)) d.μ (historyEvent d a E) := by
  have m := moment_unit d ad n j
  have u := cost_unit d ad n j a
  have l := fair_law d.m
  have f := rail_finite (moment_path_unit d ad n j (S k)) l
  have b := pull_borel d.e e
  have w := mark_fork h (obsPull M d.G d.B E)
  have split : railIntegral (momentPath d n j (S k)) d.μ (historyEvent d a E) =
      CutAdd M (railIntegral (momentPath d n j (S k)) d.μ (historyEvent d (extend a 0) E))
        (railIntegral (momentPath d n j (S k)) d.μ (historyEvent d (extend a 1) E)) := by
    unfold historyEvent
    rw [w.1]
    exact f.add (marked_borel _ b) (marked_borel _ b) w.2.1
  unfold costPath momentPath at *
  rw [split,path_transport d ad u (cost_path_unit d ad n j k) h e,
    path_transport d ad (m a) (moment_path_unit d ad n j k) h e,
    path_transport d ad (m _) (moment_path_unit d ad n j (S k)) (child h (.inl rfl)) e,
    path_transport d ad (m _) (moment_path_unit d ad n j (S k)) (child h (.inr rfl)) e]
  have p := prefix_unit d ad
  have g := (p a).mul (next_mean_unit d a (m (extend a 0)) (m (extend a 1)))
  have o := observed_finite d
  exact (rail_add_local ((p a).mul u) ((p a).mul (m a)) g o e
    (fun _ t => multiply_increment d ad n j h (s _ t))).symm.trans
    (rail_add_local ((p _).mul (m _)) ((p _).mul (m _)) g o e
      (fun _ t => multiply_mean d ad h (m _) (m _) (s _ t)))

end IU881.Freeze
