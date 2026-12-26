import HeadBlocks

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

def after (s : HistFn) (h m : ℕ) := push (push h m) (s (push h m))
def Ready (s : HistFn) (r : Tape) :=
  ∀ h b, Fits h r → ∃ m, tag m = b ∧ Fits (after s h m) r

def Need (s : HistFn) (n k : ℕ) (r : Tape) :=
  width n.unpair.1 ≤ k ∧
    (Fits n.unpair.1 r → ∃ m, tag m = n.unpair.2.testBit 0 ∧
      width (after s n.unpair.1 m) ≤ k ∧ Fits (after s n.unpair.1 m) r)

theorem ready_of_need (s : HistFn) (r : Tape) (h : ∀ n, ∃ k, Need s n k r) : Ready s r := by
  intro j b hj
  obtain ⟨_,_,t⟩ := h (Nat.pair j b.toNat)
  simp only [Nat.unpair_pair] at t
  obtain ⟨m,hm,_,u⟩ := t hj
  exact ⟨m,hm.trans (by cases b <;> decide),u⟩

theorem fits_shift {h k : ℕ} {r t : Tape} (hr : Fits h r) (le : width h ≤ k)
    (eq : ∀ i < k, t i = r i) : Fits h t :=
  fun i hi => (eq i (hi.trans_le le)).trans (hr i hi)

theorem need_shift {s : HistFn} {n k l : ℕ} {r t : Tape} (h : Need s n k r) (le : k ≤ l)
    (eq : ∀ i < k, t i = r i) : Need s n l t := by
  refine ⟨h.1.trans le,fun ht => ?_⟩
  obtain ⟨m,hm,hk,hr⟩ := h.2 (fits_shift ht h.1 (fun i hi => (eq i hi).symm))
  exact ⟨m,hm,hk.trans le,fits_shift hr hk eq⟩

theorem need_dense (s : HistFn) (n l : ℕ) (x : Tape) :
    ∃ k > l, ∃ y : Tape, (∀ i < l, y i = x i) ∧ Need s n k y := by
  let h := n.unpair.1
  by_cases t : Fits h x
  · obtain ⟨m,hm,hl,q⟩ := extend_block h l x t (n.unpair.2.testBit 0)
    let w := after s h m
    have big : width (push h m) < width w := by
      unfold w after
      rw [width_push (push h m)]
      omega
    have more : width h ≤ width w := by rw [width_push] at big; omega
    refine ⟨width w,hl.trans big,prefixOf w,?_,more,fun _ => ⟨m,hm,le_rfl,fun _ _ => rfl⟩⟩
    intro i hi
    exact (prefix_push (push h m) _ i (hi.trans hl)).trans (q i (hi.trans hl)).symm
  · refine ⟨width h+l+1,by omega,x,fun _ _ => rfl,show width h ≤ _ by omega,?_⟩
    exact fun hh => (t hh).elim

theorem codeAfter {s : HistFn} (hs : seqCode s ∈ M) (hx : Num T x) (hy : Num T y) :
    Num T (fun a => after s (x a) (y a)) :=
  codePush (codePush hx hy) ((V.const hs).read (codePush hx hy))

theorem codeTag (hx : Num T x) : D T (fun a => tag (x a) = true) :=
  testCode hx.right.right (Num.const 0)

theorem sameBool {p q : α → Bool} (hp : D T (fun a => p a = true))
    (hq : D T (fun a => q a = true)) : D T (fun a => p a = q a) := by
  apply (hp.iff hq).congr
  intro a
  cases p a <;> cases q a <;> decide

theorem codeNeed {s : HistFn} (hs : seqCode s ∈ M) {r : α → Tape}
    (hx : Num T x) (hy : Num T y) (hr : V T (fun a => IU1082.real (r a))) :
    D T (fun a => Need s (x a) (y a) (r a)) := by
  have j := Num.last T
  have a := codeAfter hs (hx.left.up (N Z)) j
  have b := sameBool (codeTag j) (testCode (hx.right.up (N Z)) (Num.const 0))
  have v := (codeWidth a).le (hy.up (N Z))
  exact ((codeWidth hx.left).le hy).and ((codeFits hx.left hr).imp
    (D.some (N Z) (b.and (v.and (codeFits a (hr.up (N Z)))))))

theorem prefix_code (hx : Num T x) : V T (fun a => IU1082.real (prefixOf (x a))) :=
  V.real (codePrefix (hx.up (N Z)) (Num.last T))

theorem width_zero : width 0 = 0 := by rw [width,size_zero]; rfl

theorem prefix_long (x : Tape) (k : ℕ) :
    ∃ m, k < width m ∧ Fits m x := by
  obtain ⟨m,_,h,t⟩ := extend_block 0 k x (by intro j hj; rw [width_zero] at hj; omega) false
  exact ⟨_,h,t⟩

end InternalRHead
