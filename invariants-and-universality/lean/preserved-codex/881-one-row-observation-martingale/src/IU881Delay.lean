import IU881LimitBorel

/-! For a relatively open observation event, wait past a requested
depth and until the observed prefix certifies membership. These stopped
prices are internally indexed bounded countably simple approximants. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500
variable {G B μ E : M.obj} {p x : Real M} {a n w : N M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M}

def waitFor (M : Model.{u}) (G B E : M.obj) (n : N M) :=
  withinTest M G B E (fun w => n ≤ lo w)

theorem waitForD (G B E : M.obj) (b : Num A i) (c : Num A j) :
    D A (fun t => waitFor M G B E (i t) (j t)) :=
  (b.le c.lo).and (dsub (observationCellV _ _ c) (V.const E))

theorem waitLocal (G B E : M.obj) (n : N M) : LocalPred M (waitFor M G B E n) :=
  fun c => waitForD G B E (Num.const n) c

theorem wait_hits (e : obstructs p G B) (c : obsCover M G B E E) (n : N M) :
    hitSet M G B (waitFor M G B E n) = E := by
  have s : frequent M G B E (fun w => n ≤ lo w) := by
    intro t _ k
    refine ⟨plus k n,leP _ _,?_⟩
    simp only [atDepth,Cyl,lo_tab]
    exact leQ _ _
  have t := refine_cover e c (P:=fun w => n ≤ lo w) (fun v => (Num.const n).le v.lo) s
  exact M.ext _ _ fun j => ⟨t.2 j,t.1.2.1 j⟩

theorem cell_open (e : obstructs p G B) (w : N M) :
    obsCover M G B (observationCell M G B w) (observationCell M G B w) := by
  refine ⟨observationCell_borel e w,fun _ h => h,fun t h => ⟨lo w,fun k b z v => ?_⟩⟩
  obtain ⟨u,g⟩ := (observationCell_mem _ _ _ _).mp v
  exact (observationCell_mem _ _ _ _).mpr
    ⟨u,((observationCell_mem _ _ _ _).mp h).2.transfer ((agreeCyl g).mono b)⟩

def delay (M : Model.{u}) (G B E : M.obj) (n : N M) (x : Real M) :=
  minim (fun k => waitFor M G B E n (Cyl (observation M G B x) k))

theorem delay_num (G B E : M.obj) (b : Num A i) (v : RV A y) :
    Num A (fun t => delay M G B E (i t) (y t)) :=
  minD (P:=fun t k => waitFor M G B E (i t) (Cyl (observation M G B (y t)) k))
    (waitForD _ _ _ b.up (cylD (observationV _ _ v).up (Num.norm (V.last A))))

theorem delay_spec (e : obstructs p G B) (c : obsCover M G B E E)
    (hx : M.mem x.v E) (n : N M) :
    Machine.Smallest (fun k => waitFor M G B E n (Cyl (observation M G B x) k))
      (delay M G B E n x) := by
  apply min_spec (P:=fun k => waitFor M G B E n (Cyl (observation M G B x) k))
    (fun i => waitLocal _ _ _ _ (cylD (RV.const _) i))
  have t := hit_spec e (waitLocal G B E n) x.v
  rw [wait_hits e c,view_eq] at t
  exact (t.mp hx).2

theorem delay_ge (e : obstructs p G B) (c : obsCover M G B E E)
    (hx : M.mem x.v E) (n : N M) : n ≤ delay M G B E n x := by
  have h := (delay_spec e c hx n).1.1
  rwa [Cyl,lo_tab] at h

def delayedPrice (M : Model.{u}) (G B μ E : M.obj) (a n : N M) (x : Real M) :=
  if M.mem x.v E then priceOn M G B μ a (observation M G B x) (delay M G B E n x) else M.empty

theorem delayedV (G B μ E : M.obj) (u : Num A i) (b : Num A j) (v : RV A y) :
    V A (fun t => delayedPrice M G B μ E (i t) (j t) (y t)) :=
  V.ite (v.v.mem (V.const E))
    (priceOnV G B μ u (observationV G B v) (delay_num G B E b v)) (V.const _)

theorem delayed_table (G B μ E : M.obj) (a : N M) (x : Real M) :
    wordTable M (NumberCuts M) (fun n => delayedPrice M G B μ E a n x) := by
  apply word_table (delayedV _ _ _ _ (Num.const _) (Num.norm (V.root M)) (RV.const _))
  intro n
  unfold delayedPrice
  split
  · exact ratio_cut _ _ _
  exact numerical_zero _

theorem delay_cell (e : obstructs p G B) (c : obsCover M G B E E) (μ : M.obj) (a : N M)
    (h : M.mem x.v (stopCell M G B (waitFor M G B E n) w)) :
    delayedPrice M G B μ E a n x = prediction M G B μ a w := by
  obtain ⟨t,b⟩ := (stopCell_spec _ _ _ _ _).mp h
  have hx := t.2.1.2 _ b
  rw [observationCell_mem,view_eq] at b
  have r := (canonical_word t.1 _).mp b.2
  have z := (firstTest_cyl (waitFor M G B E n) (observation M G B x) (lo w)).mp (by rwa [← r])
  have k := (delay_spec e c hx n).eq z
  rw [delayedPrice,ite_eq_left hx,priceOn,k,← r]

theorem delay_limit (e : obstructs p G B) (c : obsCover M G B E E)
    (hx : M.mem x.v E)
    (b : tendsToCut M (priceOn M G B μ a (observation M G B x))
      (limitPrice M G B μ a (observation M G B x))) :
    tendsToCut M (fun n => delayedPrice M G B μ E a n x)
      (limitPrice M G B μ a (observation M G B x)) := by
  constructor
  · intro q h
    obtain ⟨n,t⟩ := b.1 _ h
    exact ⟨n,fun i d => by simp only [delayedPrice,ite_eq_left hx]; exact t _ (ll d (delay_ge e c hx i))⟩
  intro q r u h
  obtain ⟨n,t⟩ := b.2 q r u h
  exact ⟨n,fun i d => by simp only [delayedPrice,ite_eq_left hx]; exact t _ (ll d (delay_ge e c hx i))⟩

theorem delay_integral (m : NativeFair M μ) (e : obstructs p G B)
    (c : obsCover M G B E E) (a n : N M) :
    Maps M M.omega (NumberCuts M) (stoppedWeights M G B μ (waitFor M G B E n) a) ∧
    CountableCutSum M (stoppedWeights M G B μ (waitFor M G B E n) a) = read M μ (marked M a E) := by
  have h := stopped_integral m e (waitLocal G B E n) a
  rwa [wait_hits e c] at h

end IU881.Freeze
