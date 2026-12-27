import IU881StopTests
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

theorem bin_exists (m : N M) (x : Real M) :
    ∃ i, i < pow m ∧ M.mem x.v (priceBin d m i) := by
  have v : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  obtain ⟨j,h,k⟩ := Machine.least (P:=fun i => ¬ M.mem x.v (upperBin d m i))
    ((V.const x.v).mem (upperV d (Num.const m) (Num.norm (V.root M)))).neg
    ⟨pow m,by rw [upper_end]; exact M.empty_spec _⟩
  rcases casesN j with rfl|⟨i,rfl⟩
  · rw [upper_start] at h
    exact (h v).elim
  have l : S i ≤ pow m := (split_lt (pow m) (S i)).resolve_left
    (fun r => k _ r (by change ¬ M.mem x.v (upperBin d m (pow m)); rw [upper_end]; exact M.empty_spec _))
  exact ⟨i,Sle.mp l,(clopenDiff_spec _ _ _).mpr ⟨Classical.byContradiction (k i (next i)),h⟩⟩

theorem close_eventually (u : delayedReadback M d.G d.B d.μ E Dset d.a) (m : N M)
    (z : M.mem x.v Dset) (h : M.mem x.v E) :
    ∃ b, ∀ n, b ≤ n → closeAt d E m n x := by
  let f := fun i => delayedPrice M d.G d.B d.μ E d.a i x
  have t : tendsToCut M f (rawPrice d x.v) := by
    rw [rawPrice,view_eq]
    exact u.2.2.2.2 x z h
  have v (j : N M) : M.mem (f j) (NumberCuts M) := by
    have r := u.2.2.2.1 x
    have b := r.1.2 _ j.ok; rw [r.2] at b; exact b
  obtain ⟨i,_,b⟩ := bin_exists d m x
  obtain ⟨g,k⟩ := (clopenDiff_spec _ _ _).mp b
  have l : ∃ n, ∀ j, n ≤ j → M.sub (gridCut m i) (f j) := by
    rcases casesN i with rfl|⟨i,rfl⟩
    · rw [grid_zero]; exact ⟨0,fun _ _ => subNil _⟩
    obtain ⟨n,a⟩ := t.1 _ ((upper_next d m i _).mp g).2
    rw [grid_next]
    exact ⟨n,fun j r => rational_cut_below_positive (v j) (a _ r)⟩
  obtain ⟨n1,a⟩ := l
  have c : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  obtain ⟨n2,r⟩ := t.2 _ _ (grid_lt m i) (fun w => k ((upper_next _ _ _ _).mpr ⟨c,w⟩))
  refine ⟨plus n1 n2,fun j s => ⟨i,b,h,a _ (ll (leP _ _) s),?_⟩⟩
  rw [grid_next]
  exact rational_not_mem (v j) (r _ (ll (leQ _ _) s))

theorem close_bounds (E : M.obj) (m n : N M) (x : Real M)
    (h : closeAt d E (S m) n x) :
    let T := delayedPrice M d.G d.B d.μ E d.a n x
    M.sub (rawPrice d x.v) (CutAdd M T (mesh m)) ∧
    M.sub T (CutAdd M (rawPrice d x.v) (mesh m)) := by
  obtain ⟨i,v,_,l,r⟩ := h
  obtain ⟨a,b⟩ := bin_round d (S m) i v
  have g := grid_mem (S m) i
  have z := mesh_mem (S m)
  have t : M.mem (delayedPrice M d.G d.B d.μ E d.a n x) (NumberCuts M) := by
    have y := delayed_table d.G d.B d.μ E d.a x
    have b := y.1.2 _ n.ok; rw [y.2] at b; exact b
  have k := cut_add_increasing z z
  rw [mesh_half] at k
  rw [grid_step,grid_step,cut_add_assoc g z z,mesh_half] at r
  exact ⟨subChain b (cut_add_mono g z t (mesh_mem m) l k),
    subChain r (cut_add_mono g (mesh_mem m) (rawCut d x.v) (mesh_mem m) a (subId _))⟩

def safeFrom (E : M.obj) (m b : N M) (x : Real M) :=
  ∀ n, b ≤ n → closeAt d E (S m) n x

theorem safeFromD (E : M.obj) (m : N M) (u : Num A i) (v : RV A y) :
    D A (fun t => safeFrom d E m (i t) (y t)) := by
  apply D.allN
  have j := Num.norm (V.last A)
  exact (u.up.le j).imp (closeAtD d _ _ j v.up)

theorem safe_borel (u : delayedReadback M d.G d.B d.μ E Dset d.a) (m b : N M) :
    M.mem (tapeSet M (safeFrom d E m b)) (ActualBorel M) := by
  apply borel_all (F:=fun n x => b ≤ n → closeAt d E (S m) n x)
    (fun j v => ((Num.const b).le j).imp (closeAtD d _ _ j v))
  intro n
  by_cases k : b ≤ n
  · simp only [k,true_implies]
    exact closeAt_borel d u _ _
  simp only [k,false_implies]
  exact event_true M

def lateGood (E S : M.obj) (m b : N M) :=
  TapeMeet M (TapeMeet M E S) (tapeSet M (safeFrom d E m b))

theorem lateV (E S : M.obj) (m : N M) (u : Num A i) :
    V A (fun t => lateGood d E S m (i t)) :=
  vTapeMeet (V.const _) (vcut (V.const _) (safeFromD d E m u.up (RV.view (V.last A))))

theorem late_spec (E S : M.obj) (m b : N M) (x : Real M) :
    M.mem x.v (lateGood d E S m b) ↔ (M.mem x.v E ∧ M.mem x.v S) ∧ safeFrom d E m b x := by
  rw [lateGood,tapeMeet_spec,tapeMeet_spec,tapeSet_real (P:=safeFrom d E m b)
    (fun v => safeFromD d E m (Num.const b) v)]

theorem late_table (u : delayedReadback M d.G d.B d.μ E Dset d.a)
    (e : M.mem E (ActualBorel M)) (s : M.mem Dset (ActualBorel M)) (m : N M) :
    wordTable M (ActualBorel M) (lateGood d E Dset m) ∧
    Increasing M (wordGraph M (lateGood d E Dset m)) ∧
    ∀ t, M.mem t (TapeMeet M E Dset) ↔
      ∃ i : N M, M.mem t (read M (wordGraph M (lateGood d E Dset m)) i.v) := by
  have g := word_table (lateV d E Dset m (Num.norm (V.root M)))
    (fun i => borel_meet (borel_meet e s) (safe_borel d u m i))
  refine ⟨g,?_,?_⟩
  · intro i j l t
    rw [g.2,g.2]
    intro h
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp e).1 _
      ((tapeMeet_spec _ _ _).mp ((tapeMeet_spec _ _ _).mp h).1).1)
    rw [late_spec] at h ⊢
    exact ⟨h.1,fun n k => h.2 n (ll l k)⟩
  intro t
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (borel_meet e s)).1 _ h)
    obtain ⟨v,z⟩ := (tapeMeet_spec _ _ _).mp h
    obtain ⟨i,b⟩ := close_eventually d u (S m) z v
    exact ⟨i,by rw [g.2,late_spec]; exact ⟨⟨v,z⟩,b⟩⟩
  rintro ⟨i,h⟩
  rw [g.2] at h
  exact ((tapeMeet_spec _ _ _).mp h).1
end IU881.Freeze
