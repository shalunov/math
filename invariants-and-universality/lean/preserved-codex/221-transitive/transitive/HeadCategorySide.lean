import HeadFusion

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

theorem counter_First {s : HistFn} (Z : TransitiveZF M) (hs : seqCode s ∈ M)
    (x y : R M) (hx : Fits (push 0 (s 0)) x.val) (hr : Ready s x.val) :
    ∃ p : HistFn, seqCode p ∈ M ∧ Follows s 0 p ∧ readTape p = x.val ∧
      ∀ n, tag (p (n+n+1)) = y.val n := by
  let first := fun h => push h (s h)
  let act := fun n h => selectDigit s x.val y.val n (first h)
  let H : HistFn := Nat.rec (motive:=fun _ => ℕ) 0 (fun n h => push (first h) (act n h))
  have v : Num (N Z) id := V.self _
  have k := Num.last ((N Z).prod (N Z))
  have u := codePush k ((V.const hs).read k)
  have m := codeDigit hs (V.const x.property) (V.const y.property) ((Num.last (N Z)).up _) u
  have hc : Num (N Z) H :=
    Num.iter (s:=fun _ n h => push (first h) (act n h)) v (Num.const 0) (codePush u m)
  have h : Rounds H (fun n => s (H n)) (fun n => act n (H n)) := ⟨rfl,fun _ => rfl⟩
  have advance (n : ℕ) (hn : Fits (first (H n)) x.val) :
      tag (act n (H n)) = y.val n ∧ Fits (first (H (n+1))) x.val :=
    least_spec (hr _ (y.val n) hn)
  have ready (n : ℕ) : Fits (first (H n)) x.val := by
    induction n with
    | zero => exact hx
    | succ n ih => exact (advance n ih).2
  refine ⟨run H,codeRun hc,h.followI (fun _ => rfl),
    fits_run h (fun n => fits_pop (ready n)),fun n => ?_⟩
  rw [h.second]
  exact (advance n (ready n)).1

def CatStrategy (e : Numbering A) (a : Samples A) (f : Output A hS) (s : HistFn) :=
  seqCode s ∈ M ∧ ∀ p : HistFn, seqCode p ∈ M → Follows s 1 p → Success e a f p

/-- Choose the input first. Only then invoke countability for that
one class. Every prescribed bit of the resulting complete list is played. -/
theorem category_strategy (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    ∃ s, CatStrategy e a f s := by
  rcases selectionGame ad e a f with h|h
  · obtain ⟨s,hs,win⟩ := h.response Z
    obtain ⟨x,hx,hr⟩ := ready_real hs Z (push 0 (s 0))
    obtain ⟨y,hy⟩ := responseList e a f cnt x
    obtain ⟨p,hp,hf,he,ht⟩ := counter_First Z hs x y hx hr
    have lose := (game_spec e a f p hp).mp ((win p hp hf).mpr rfl)
    exfalso
    apply lose
    refine ⟨splitReal e x,splitReal (numIndex Z) y,?_,?_,hy⟩
    · rw [split_spec]
      exact funext fun i => funext fun j => (congrFun he (Nat.pair (e.num i) j)).symm
    · rw [split_spec]
      funext i j
      unfold answer
      rw [two_mul]
      exact (ht (Nat.pair i j)).symm
  · obtain ⟨s,hs,win⟩ := h.response Z
    refine ⟨s,hs,fun p hp hf => by_contra fun hn => ?_⟩
    exact Nat.one_ne_zero ((win p hp hf).mp ((game_spec e a f p hp).mpr hn))

theorem game_sides (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    FairStrategy e a f (Box.real Z).set 1 ∧ ∃ s, CatStrategy e a f s :=
  ⟨fair_strategy ad e a cnt f,category_strategy ad e a cnt f⟩

end InternalRHead
