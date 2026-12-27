import IU881LateGood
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

theorem conull_meet (m : NativeFair M μ) (e : M.mem E (ActualBorel M))
    (s : M.mem Dset (ActualBorel M)) (h : read M μ Dset = CutOne M) :
    read M μ E = read M μ (TapeMeet M E Dset) := by
  let X := TapeMeet M E Dset
  have x := borel_meet e s
  have a : M.sub X E := fun _ v => ((tapeMeet_spec _ _ _).mp v).1
  have b := (actualBorel_sigma M).2.2.1 _ s
  have v := m.1.1.2 _ b
  have y := probability_complement_sum m.1 s
  rw [h,cutAdd_comm (cutOne_mem M) v] at y
  have r := numerical_zero M
  have o := cutOne_mem M
  have z : M.sub (read M μ (ClopenDiff M (IU882.C M) Dset)) M.empty := by
    apply bounded_cut_cancel _ _ (CutOne M) v r o (probability_cut_bounded m.1 b) (subNil _) (subId _)
    rw [y,cutAdd_comm r o,cut_add_zero o]
    exact subId _
  have u : M.sub (ClopenDiff M E X) (ClopenDiff M (IU882.C M) Dset) := by
    intro t l
    obtain ⟨j,k⟩ := (clopenDiff_spec _ _ _).mp l
    exact (clopenDiff_spec _ _ _).mpr ⟨((actualBorel_spec _).mp e).1 _ j,
      fun q => k ((tapeMeet_spec _ _ _).mpr ⟨j,q⟩)⟩
  have w := eqSub (subChain (probability_mono m.1 (borel_diff_two e x) b u) z) (subNil _)
  rw [finite_split (law_finite (fair_law m)) e x a,w,cutAdd_comm r (m.1.1.2 _ x),
    cut_add_zero (m.1.1.2 _ x)]

theorem late_bad_small (u : delayedReadback M d.G d.B d.μ E Dset d.a)
    (e : M.mem E (ActualBorel M)) (s : M.mem Dset (ActualBorel M)) (h : read M d.μ Dset = CutOne M)
    (m r : N M) :
    ∃ i, ∀ k, i ≤ k →
      M.sub (read M d.μ (ClopenDiff M E (lateGood d E Dset m k))) (mesh r) := by
  have a := borel_meet e s
  obtain ⟨v,b,y⟩ := late_table d u e s m
  obtain ⟨i,t⟩ := tail_small d.m a v.1 b y r
  rw [v.2] at t
  have g : M.mem (lateGood d E Dset m i) (ActualBorel M) := by rw [← v.2]; exact v.1.2 _ i.ok
  have l : M.sub (lateGood d E Dset m i) (TapeMeet M E Dset) :=
    fun _ z => ((tapeMeet_spec _ _ _).mp z).1
  have q := subChain l (show M.sub (TapeMeet M E Dset) E from fun _ z => ((tapeMeet_spec _ _ _).mp z).1)
  have f := law_finite (fair_law d.m)
  have w := conull_meet d.m e s h
  rw [finite_split f e g q,finite_split f a g l] at w
  have j := borel_diff_two e g
  have k := borel_diff_two a g
  have r1 := bounded_cut_cancel _ _ _ (f.value j) (f.value k) (f.value g)
    (probability_cut_bounded d.m.1 j) (probability_cut_bounded d.m.1 k) (probability_cut_bounded d.m.1 g)
    (fun _ z => w ▸ z)
  refine ⟨i,fun n z => ?_⟩
  have b1 : M.mem (lateGood d E Dset m n) (ActualBorel M) := by rw [← v.2]; exact v.1.2 _ n.ok
  apply subChain _ (subChain r1 t)
  apply probability_mono d.m.1 (borel_diff_two e b1) j
  have y1 := b i n z
  rw [v.2,v.2] at y1
  intro t c
  rw [clopenDiff_spec] at c ⊢
  exact ⟨c.1,fun r => c.2 (y1 t r)⟩

def closeCuts (M : Model.{u}) (X Y D : M.obj) :=
  M.sub X (CutAdd M Y D) ∧ M.sub Y (CutAdd M X D)

theorem stop_close (u : delayedReadback M d.G d.B d.μ E Dset d.a)
    (m n w : N M) {t : M.obj} (l : M.mem t (lateGood d E Dset m n))
    (b : M.mem t (read M (delayRow M d.G d.B E n) w.v)) :
    closeCuts M (rawPrice d t) (prediction M d.G d.B d.μ d.a w) (mesh m) := by
  have a := u.2.2.1 n
  obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (a.1.2 _ w.ok)).1 t b)
  have g := ((late_spec d _ _ _ _ _).mp l).2 n (refl _)
  have r := close_bounds d E m n x g
  simp only [a.2.2.2.2.1 w x b] at r
  exact r
end IU881.Freeze
