import IU881MeasureTail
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

theorem event_congr {P : Real M → Prop} (z : Region M P)
    (b : M.mem X (ActualBorel M)) (h : ∀ y : Real M, P y ↔ M.mem y.v X) :
    tapeSet M P = X := by
  apply M.ext
  intro t
  by_cases c : M.mem t (IU882.C M)
  · obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp c
    rw [tapeSet_real z,h]
  exact iff_of_false (fun v => c ((tapeSet_mem z _).mp v).1)
    (fun v => c (((actualBorel_spec _).mp b).1 _ v))

theorem event_mem_borel (z : M.mem X (ActualBorel M)) :
    M.mem (tapeSet M (fun y => M.mem y.v X)) (ActualBorel M) := by
  rw [event_congr (P:=fun y => M.mem y.v X) (fun v => v.v.mem (V.const _)) z (fun _ => Iff.rfl)]
  exact z

theorem event_true (M : Model.{u}) : M.mem (tapeSet M (fun _ => True)) (ActualBorel M) := by
  have id : Region M (fun _ => True) := by
    intro Γ A x _
    exact (D.no A).neg.congr (fun _ => iff_of_true (fun h => h) trivial)
  exact closed_borel id (fun _ h => (h trivial).elim)

def stopBand (E : M.obj) (m n i : N M) (x : Real M) :=
  let t := delayedPrice M d.G d.B d.μ E d.a n x
  M.mem x.v E ∧ M.sub (gridCut m i) t ∧ M.sub t (gridCut m (S (S i)))

theorem stopBandD (E : M.obj) (m : N M) (b : Num A i) (c : Num A j) (v : RV A y) :
    D A (fun t => stopBand d E m (i t) (j t) (y t)) := by
  have r := delayedV d.G d.B d.μ E (Num.const d.a) b v
  exact (v.v.mem (V.const E)).and ((dsub (gridV (Num.const m) c) r).and
    (dsub r (gridV (Num.const m) c.s.s)))

theorem stopBand_borel
    (u : delayedReadback M d.G d.B d.μ E Dset d.a) (m n i : N M) :
    M.mem (tapeSet M (stopBand d E m n i)) (ActualBorel M) := by
  obtain ⟨b,_,eq,_,c,_⟩ := u.2.2.1 n
  let R := delayRow M d.G d.B E n
  let P := fun w : N M => M.sub (gridCut m i) (prediction M d.G d.B d.μ d.a w) ∧
    M.sub (prediction M d.G d.B d.μ d.a w) (gridCut m (S (S i)))
  let bank := fun w : N M => if P w then read M R w.v else M.empty
  have t : wordTable M (ActualBorel M) bank := by
    apply word_table
    · have w := Num.norm (V.root M)
      have v := predictionV d.G d.B d.μ (Num.const d.a) w
      exact V.ite ((dsub (V.const _) v).and (dsub v (V.const _)))
        ((V.const R).rd w.v) (V.const _)
    intro w
    unfold bank; split
    · exact b.2 _ w.ok
    exact borel_empty _
  have g := (actualBorel_sigma M).2.2.2 _ t.1
  have h : Region M (stopBand d E m n i) := fun z => stopBandD d E m (Num.const _) (Num.const _) z
  suffices k : tapeSet M (stopBand d E m n i) = RosterUnion M (wordGraph M bank) by rwa [k]
  apply event_congr h g
  intro x
  have j : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [rosterUnion_spec,and_iff_right j]
  constructor
  · rintro ⟨l,a,f⟩
    rw [← eq,rosterUnion_spec] at l
    obtain ⟨_,w,v⟩ := l
    have z : P w := by unfold P; rw [← c w x v]; exact ⟨a,f⟩
    exact ⟨w,by rw [t.2,show bank w = read M R w.v from ite_eq_left z]; exact v⟩
  rintro ⟨w,r⟩
  rw [t.2] at r
  by_cases a : P w
  · rw [show bank w = read M R w.v from ite_eq_left a] at r
    have y : M.mem x.v E := by rw [← eq,rosterUnion_spec]; exact ⟨j,w,r⟩
    unfold stopBand
    simp only [c w x r]
    exact ⟨y,a⟩
  rw [show bank w = M.empty from ite_eq_right a] at r
  exact (M.empty_spec _ r).elim

def closeAt (E : M.obj) (m n : N M) (x : Real M) :=
  ∃ i, M.mem x.v (priceBin d m i) ∧ stopBand d E m n i x

theorem closeAtD (E : M.obj) (m : N M) (c : Num A i) (v : RV A y) :
    D A (fun t => closeAt d E m (i t) (y t)) := by
  apply D.exN
  have j := Num.norm (V.last A)
  exact (v.v.up.mem (binV d (Num.const m) j)).and (stopBandD d E m c.up j v.up)

theorem closeAt_borel (u : delayedReadback M d.G d.B d.μ E Dset d.a) (m n : N M) :
    M.mem (tapeSet M (closeAt d E m n)) (ActualBorel M) := by
  apply roster_borel (F:=fun i x => M.mem x.v (priceBin d m i) ∧ stopBand d E m n i x)
    (fun j v => (v.v.mem (binV d (Num.const _) j)).and (stopBandD d E m (Num.const _) j v))
  intro i
  exact borel_and (fun v => v.v.mem (V.const _)) (fun v => stopBandD _ _ _ (Num.const _) (Num.const _) v)
    (event_mem_borel (borel_diff_two (upper_borel d _ _) (upper_borel d _ _)))
    (stopBand_borel d u m n i)
end IU881.Freeze
