import HeadRequirements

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

def Longer (h k : ℕ) := width h < width k ∧ Fits h (prefixOf k)

theorem codeLonger (hx : Num T x) (hy : Num T y) :
    D T (fun a => Longer (x a) (y a)) :=
  ((codeWidth hx).lt (codeWidth hy)).and (codeFits hx (prefix_code hy))

theorem longer_limit {c : HistFn} (hc : Num (N Z) c) (he : ∀ n, Longer (c n) (c (n+1))) :
    ∃ x : R M, ∀ n, Fits (c n) x.val := by
  have mono : StrictMono (fun n => width (c n)) :=
    strictMono_nat_of_lt_succ fun n => (he n).1
  have le (n m : ℕ) (h : n ≤ m) : Fits (c n) (prefixOf (c m)) := by
    induction h with
    | refl => exact fun _ _ => rfl
    | step h ih => exact fits_shift ih (mono.monotone h) (he _).2
  let r : Tape := fun j => prefixOf (c (j+1)) j
  have vr : V (N Z) (fun _ => IU1082.real r) := by
    have j := Num.last (N Z)
    exact V.real (x:=fun _ => r) (codePrefix (hc.comp (f:=fun a : ℕ × ℕ => a.2+1) j.succ.v) j)
  refine ⟨⟨r,vr.memM 0⟩,fun n j hj => ?_⟩
  rcases le_total n (j+1) with h|h
  · exact le _ _ h j hj
  · exact (le _ _ h j (mono.id_le _)).symm

theorem ready_real {s : HistFn} (hs : seqCode s ∈ M) (Z : TransitiveZF M) (i : ℕ) :
    ∃ x : R M, Fits i x.val ∧ Ready s x.val := by
  let step := fun n h j => Longer h j ∧ Longer i j ∧ Need s n (width j) (prefixOf j)
  let P := (N Z).prod (N Z)
  have n : Num (P.prod (N Z)) (fun t => t.1.1) := (V.fst (N Z) (N Z)).up (N Z)
  have h := (Num.last (N Z)).up (N Z)
  have j := Num.last P
  have d := (codeLonger h j).and ((codeLonger (Num.const i) j).and
    (codeNeed hs n (codeWidth j) (prefix_code j)))
  let inv := fun h => width i ≤ width h ∧ Fits i (prefixOf h)
  have go (n h : ℕ) (hi : inv h) : ∃ j, step n h j := by
    obtain ⟨k,hk,y,hy,hn⟩ := need_dense s n (width h) (prefixOf h)
    obtain ⟨j,hj,xj⟩ := prefix_long y k
    have ht : Longer h j := ⟨hk.trans hj,fun l hl => (xj l (hl.trans (hk.trans hj))).symm.trans
      (hy l hl)⟩
    exact ⟨j,ht,⟨hi.1.trans_lt ht.1,fits_shift hi.2 hi.1 ht.2⟩,
      need_shift hn hj.le (fun l hl => (xj l (hl.trans hj)).symm)⟩
  obtain ⟨c,hc,hi,he⟩ := branch (Z:=Z) inv i ⟨le_rfl,fun _ _ => rfl⟩ step d go
    (fun _ _ _ u => ⟨u.2.1.1.le,u.2.1.2⟩)
  obtain ⟨r,hr⟩ := longer_limit hc (fun n => (he n).1)
  exact ⟨r,fits_shift (hi 0).2 (hi 0).1 (hr 0),ready_of_need _ _ fun m =>
    ⟨_,need_shift (he m).2.2 le_rfl (hr (m+1))⟩⟩

theorem fits_run {H u v : HistFn} (h : Rounds H u v)
    {x : Tape} (hx : ∀ n, Fits (H n) x) : readTape (run H) = x := by
  funext j
  let n := j+1
  have lt : j < n+n := by unfold n; omega
  have hj : j < width (H n) := by
    rw [width,h.length]
    exact lt.trans_le ((start_strict _).id_le _)
  have a : ∀ i < size (H n), get (H n) i = run H i :=
    fun i hi => (h.at_round (n:=n) (i:=i) (by rwa [h.length] at hi)).symm
  exact (read_agree a hj).symm.trans (hx n j hj).symm

theorem fits_pop {h m : ℕ} {x : Tape} (hx : Fits (push h m) x) : Fits h x :=
  fits_shift (prefix_push h m) (by rw [width_push]; omega) hx

def selectDigit (s : HistFn) (x y : Tape) (n h : ℕ) :=
  least fun m => tag m = y n ∧ Fits (after s h m) x

theorem codeDigit {s : HistFn} (hs : seqCode s ∈ M) {r t : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (ht : V T (fun a => IU1082.real (t a)))
    (hn : Num T x) (hh : Num T y) :
    Num T (fun a => selectDigit s (r a) (t a) (x a) (y a)) := by
  have m := Num.last T
  have raw := (hn.v.mem ht).congr (q:=fun a => t a (x a) = true) fun _ => IU1082.mem_real _ _
  have v := sameBool (codeTag m) (raw.up (N Z))
  have f := codeFits (codeAfter hs (hh.up (N Z)) m) (hr.up (N Z))
  exact codedLeast (p:=fun a l => tag l = t a (x a) ∧ Fits (after s (y a) l) (r a)) (v.and f)

end InternalRHead
