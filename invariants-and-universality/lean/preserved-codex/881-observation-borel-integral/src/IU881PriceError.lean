import IU881BadTail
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
variable (d : PriceData M)

theorem piece_error (x : M.mem X (ActualBorel M)) (y : M.mem Y (ActualBorel M))
    (t : M.mem T (NumberCuts M)) (v : M.sub T (CutOne M)) (m : N M)
    (h : ∀ z, M.mem z X → ¬ M.mem z Y → closeCuts M (rawPrice d z) T (mesh m)) :
    closeCuts M (lowerIntegral d X) (CutMul M T (read M d.μ X))
      (CutAdd M (CutMul M (mesh m) (read M d.μ X)) (read M d.μ (TapeMeet M Y X))) := by
  let A := TapeMeet M Y X
  let Z := ClopenDiff M X A
  have b : M.mem A (ActualBorel M) := borel_meet y x
  have c : M.mem Z (ActualBorel M) := borel_diff_two x b
  have i : M.sub A X := fun _ u => ((tapeMeet_spec _ _ _).mp u).2
  have j : M.sub Z X := fun _ u => ((clopenDiff_spec _ _ _).mp u).1
  have good (z) (r : M.mem z Z) : closeCuts M (rawPrice d z) T (mesh m) := by
    obtain ⟨a,l⟩ := (clopenDiff_spec _ _ _).mp r
    exact h z a (fun k => l ((tapeMeet_spec _ _ _).mpr ⟨k,a⟩))
  have p := law_finite (fair_law d.m)
  have r := integral_finite d
  have s := mesh_mem m
  have u := p.value x
  have w := p.value b
  have k := p.value c
  have step := finite_mono p x c j
  have z := cutMul_mem s u
  constructor
  · have upper := subChain (integral_upper d c (cutAdd_mem t s) (fun a l => (good a l).1))
      (cut_left_scale_mono (cutAdd_mem t s) k u step)
    rw [mulSum t s u] at upper
    have l := cut_add_mono (r.value c) (r.value b) (cutAdd_mem (cutMul_mem t u) z) w
      upper (integral_dom d b)
    rw [cut_add_assoc (cutMul_mem t u) z w,← finite_split r x b i] at l
    exact l
  have low := integral_lower d c t s (fun a l => (good a l).2)
  have q := subChain low (cut_add_mono (r.value c) (cutMul_mem s k) (r.value x) z
    (finite_mono r x c j) (cut_left_scale_mono s k u step))
  have bad := mulRight t (cutOne_mem M) w v
  rw [unitMul w] at bad
  have l := cut_add_mono (cutMul_mem t k) (cutMul_mem t w) (cutAdd_mem (r.value x) z) w q bad
  rw [cut_add_assoc (r.value x) z w,← cut_left_distrib t k w,← finite_split p x b i] at l
  exact l

theorem stop_error (u : delayedReadback M d.G d.B d.μ E Dset d.a)
    (e : M.mem E (ActualBorel M)) (s : M.mem Dset (ActualBorel M))
    (m n w : N M) :
    let X := read M (delayRow M d.G d.B E n) w.v
    let Y := ClopenDiff M E (lateGood d E Dset m n)
    closeCuts M (lowerIntegral d X)
      (read M (stoppedWeights M d.G d.B d.μ (waitFor M d.G d.B E n) d.a) w.v)
      (CutAdd M (CutMul M (mesh m) (read M d.μ X)) (read M d.μ (TapeMeet M Y X))) := by
  have l := u.2.2.1 n
  have z := l.1.2 _ w.ok
  have b := prediction_spec d.m d.e d.a w
  have q : M.mem (lateGood d E Dset m n) (ActualBorel M) :=
    borel_meet (borel_meet e s) (safe_borel d u m n)
  dsimp only
  rw [l.2.2.2.1 w,cutMul_comm (d.m.1.1.2 _ z) b.1]
  apply piece_error d z (borel_diff_two e q) b.1 b.2.2.1
  intro t a k
  have r : M.mem t E := by
    rw [← l.2.2.1,rosterUnion_spec]
    exact ⟨((actualBorel_spec _).mp z).1 _ a,w,a⟩
  exact stop_close d u m n w (Classical.byContradiction (fun no =>
    k ((clopenDiff_spec _ _ _).mpr ⟨r,no⟩))) a

theorem stop_total_error (u : delayedReadback M d.G d.B d.μ E Dset d.a)
    (e : M.mem E (ActualBorel M)) (s : M.mem Dset (ActualBorel M)) (m n : N M) :
    closeCuts M (lowerIntegral d E) (read M d.μ (marked M d.a E))
      (CutAdd M (mesh m) (read M d.μ (ClopenDiff M E (lateGood d E Dset m n)))) := by
  let H := delayRow M d.G d.B E n
  let R := stoppedWeights M d.G d.B d.μ (waitFor M d.G d.B E n) d.a
  let Y := ClopenDiff M E (lateGood d E Dset m n)
  obtain ⟨b,g,r,_,_,w,k⟩ := u.2.2.1 n
  have y : M.mem Y (ActualBorel M) :=
    borel_diff_two e (borel_meet (borel_meet e s) (safe_borel d u m n))
  have p := law_finite (fair_law d.m)
  have f := integral_finite d
  have t := law_finite (restricted_law (fair_law d.m) y)
  have a := prefix_acc f b g
  have q := accSum (t:=fun j : N M => read M R j.v) w (fun _ => rfl)
  have err := accAdd (accScale (prefix_acc p b g) (mesh_mem m)) (prefix_acc t b g)
  have bound (i : N M) : M.sub
      (CutAdd M (CutMul M (mesh m) (read M d.μ (PrefixUnion M H i)))
        (read M (restricted M d.μ Y) (PrefixUnion M H i)))
      (CutAdd M (mesh m) (read M d.μ Y)) := by
    have v := prefixUnion_borel b i
    have j := p.value v
    rw [restricted_read _ _ v]
    exact cut_add_mono (cutMul_mem (mesh_mem m) j) (p.value (borel_meet y v)) (mesh_mem m) (p.value y)
      (weakMul (mesh_mem m) j (probability_cut_bounded d.m.1 v))
      (finite_mono p y (borel_meet y v) (fun _ h => ((tapeMeet_spec _ _ _).mp h).1))
  have s1 (i : N M) : M.sub (SumTo M R i) (read M d.μ (marked M d.a E)) := by
    rw [← k]
    exact fun _ h => (countableCutSum_has _ _).mpr ⟨i,h⟩
  have s2 (i : N M) : M.sub (lowerIntegral d (PrefixUnion M H i)) (lowerIntegral d E) := by
    apply finite_mono f e (prefixUnion_borel b i)
    have h := prefix_sub (delayRow M d.G d.B E n) i
    exact subChain h (fun j u => (show M.mem j E from by rw [← r]; exact u))
  have costs := cutAdd_mem (mesh_mem m) (p.value y)
  have two (i : N M) := stop_error d u e s m n i
  have l (i : N M) := accLe a (accAdd q err) (fun j => by
    have zz := (two j).1
    rw [restricted_read _ _ (b.2 _ j.ok)]
    exact zz) i
  have v (i : N M) := accLe q (accAdd a err) (fun j => by
    have zz := (two j).2
    rw [restricted_read _ _ (b.2 _ j.ok)]
    exact zz) i
  have z := law_values (rawIntegral_maps d) b
  have h (i : N M) : SumTo M (Values M (rawIntegralLaw d) H) i = lowerIntegral d (PrefixUnion M H i) :=
    accEq (accSum (t:=fun j : N M => lowerIntegral d (read M H j.v)) z
      (fun j => by rw [values_read,rawIntegral_read d (b.2 _ j.ok)])) a (fun _ => rfl) i
  constructor
  · intro x hx
    have j := (rawIntegral_law d).2.2.2 _ b g
    rw [r,rawIntegral_read d e] at j
    rw [j] at hx
    obtain ⟨i,hi⟩ := (countableCutSum_has _ _).mp hx
    rw [h i] at hi
    exact cut_add_mono (q.value i) (err.value i) (p.value (marked_borel _ e)) costs
      (s1 i) (bound i) x (l i x hi)
  intro x hx
  rw [← k] at hx
  obtain ⟨i,hi⟩ := (countableCutSum_has _ _).mp hx
  exact cut_add_mono (a.value i) (err.value i) (f.value e) costs (s2 i) (bound i) x (v i x hi)
end IU881.Freeze
