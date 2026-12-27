import IU881BlockTelescope
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

theorem start_grows (l : N M) (r : 0 < width M m) (i : N M) : i ≤ start l m i := by
  apply D.ind (r:=fun k => k ≤ start l m k) _ (zle _) _ i
  · have u := Num.norm (V.root M)
    exact u.le (startV l m u)
  intro k t
  exact Sle.mpr (llt t (line_strict l r (next k)))

def testLow (X : M.obj) (j : N M) (U : M.obj) (q : QPos M) (a : N M) (z : Real M) :=
  M.sub (inputCell M a) U ∧ ¬ cutHas (post d X j a z) q

theorem low_sequence (X : M.obj) (j : N M) (U : M.obj) (q : QPos M) :
    tapeSequence M (testLow d X j U q) :=
  fun i v => (dsub (inputCellV i) (V.const _)).and
    ((V.const _).mem (postV d (V.const X) (Num.const j) i v)).neg

theorem low_tests (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M)
    (U : M.obj) (q : QPos M) (a : N M) : BTest M (testLow d X j U q a) :=
  (test_const M _).conj ((post_unit d ad e j a).r.has q).neg

theorem stopped_bound (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M)
    (U : M.obj) (q : QPos M) :
    M.sub (read M d.μ (TapeMeet M X (nameHit d (testLow d X j U q))))
      (CutMul M (RationalCut M q) (read M d.μ (nameHit d (testLow d X j U q)))) := by
  let J := testLow d X j U q
  have c : tapeSequence M J := low_sequence d X j U q
  have r := low_tests d ad e j U q
  have w := nameStop_table d c r
  have p := fair_law d.m
  rw [← restricted_read d.μ X (nameHit_borel d c r)]
  apply roster_scale_le (restricted_law p e) p (rationalCut_mem q) w.1 (nameStop_disjoint d c r)
  intro a
  rw [restricted_read _ _ (w.1.2 _ a.ok),w.2]
  let E := tapeSet M (firstName J a)
  have g := firstName_test c r a
  have b : M.mem E (ActualBorel M) := g.borel
  have s : TapeMeet M X (nameStop d J a) = markedTest d (marked M a X) E := by
    rw [nameStop,historyEvent,markedTest,marked,marked,meet_sym (inputCell M a) X,meet_assoc]
  rw [s,← post_test d ad e j a b]
  have h := (post_unit d ad e j a).tape d
  apply (rail_between h p (history_borel d a b) (numerical_zero M) (rationalCut_mem q) _).2
  intro x v
  have y := (tapeSet_real g.code (observes d x)).mp ((history_mem _ _ _ _).mp v).2
  exact ⟨subNil _,rational_not_mem (h.r.cut x) y.2.1.2⟩

def reading (X : M.obj) (j l : N M) (m : Nat) (i : N M) :=
  alongHistory d (post d X j) (start l m i)

theorem reading_code (X : M.obj) (j l : N M) (m : Nat) : RailBank M (reading d X j l m) :=
  fun i v => postV d (V.const _) (Num.const j) (cylD v (startV l m i)) (observationV _ _ v)

theorem reading_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat) (i : N M) :
    UnitRail M (reading d X j l m i) :=
  along_unit d (J:=post d X j) (fun h v => postV d (V.const _) (Num.const j) h v)
    (start l m i) (fun a _ => post_unit d ad e j a)

def missed (X : M.obj) (j l : N M) (m : Nat) (q : QPos M) (x : Real M) :=
  M.mem x.v X ∧ cutHas (CutOne M) q ∧
    ∀ i : N M, ∃ k, i ≤ k ∧ ¬ cutHas (reading d X j l m k x) q

theorem missed_test (ad : AD M) (e : M.mem X (ActualBorel M)) (j l : N M) (m : Nat) (q : QPos M) :
    BTest M (missed d X j l m q) := by
  have p : RailBank M (reading d X j l m) := reading_code d X j l m
  have v : tapeSequence M (fun i x => ∃ k, i ≤ k ∧ ¬ cutHas (reading d X j l m k x) q) := by
    intro Γ A i y u z
    apply D.exN
    have k := Num.norm (V.last A)
    exact (u.up.le k).and ((V.const _).mem (p k z.up)).neg
  apply (test_mem e).conj
  apply (test_const M _).conj
  apply test_all v
  intro i
  exact test_ex (J:=fun k x => i ≤ k ∧ ¬ cutHas (reading d X j l m k x) q)
    (fun k z => ((Num.const _).le k).and ((V.const _).mem (p k z)).neg)
    (fun k => (test_const M _).conj ((reading_unit d ad e j l m k).r.has q).neg)

end IU881.Freeze.Block
