import HeadReading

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

def Agree (k : ℕ) (r t : Tape) := ∀ i < k, r i = t i

theorem agree_restrict {k l : ℕ} {r t : Tape} (h : Agree k r t) (le : l ≤ k) :
    Agree l r t := fun i hi => h i (hi.trans_le le)

theorem pick_stable (s : HistFn) (x : Tape) (hx : Ready s x) (i : ℕ) :
    ∃ k, ∀ y : Tape, Agree k x y → pick s x i = pick s y i := by
  let P := fun (z : Tape) m => tag m = false ∧ Fits (after s i m) z
  let inst (z : Tape) : DecidablePred (P z) := fun _ => Classical.propDecidable _
  by_cases ft : Fits i x
  · have ex : ∃ m, P x m := hx i false ft
    let u := Nat.find ex
    obtain ⟨k,hk⟩ := (Set.finite_range (fun j : Fin (u+1) => width (after s i j.val))).bddAbove
    refine ⟨k,fun y hy => ?_⟩
    have iff (j : ℕ) (hj : j ≤ u) : P x j ↔ P y j := by
      have b : width (after s i j) ≤ k := hk (Set.mem_range_self
        (f:=fun j : Fin (u+1) => width (after s i j.val)) ⟨j,Nat.lt_succ_of_le hj⟩)
      exact and_congr Iff.rfl ⟨fun h => fits_shift h b (fun n hn => (hy n hn).symm),
        fun h => fits_shift h b hy⟩
    have t := (iff u le_rfl).mp (Nat.find_spec ex)
    have ey : ∃ m, P y m := ⟨u,t⟩
    have l : Nat.find ey ≤ u := Nat.find_min' ey t
    change least (P x) = least (P y)
    rw [least,dite_eq_left ex,least,dite_eq_left ey]
    exact le_antisymm (Nat.find_min' ex ((iff _ l).mpr (Nat.find_spec ey))) l
  · refine ⟨width i,fun y hy => ?_⟩
    have ne (z : Tape) (hz : Agree (width i) x z) : ¬ ∃ m, P z m := by
      rintro ⟨_,_,h⟩
      exact ft (fits_shift (fits_pop (fits_pop h)) le_rfl hz)
    change least (P x) = least (P y)
    rw [least,dite_eq_right (ne x fun _ _ => rfl),least,dite_eq_right (ne y hy)]

theorem record_stable (s : HistFn) (x : Tape) (hx : Regular s x) (n : ℕ) :
    ∃ k, ∀ y : Tape, Agree k x y → record s x n = record s y n := by
  have u := ready_of_need _ _ hx
  have stable (i : ℕ) : ∃ k, ∀ y : Tape, Agree k x y → walk s x i = walk s y i := by
    induction i with
    | zero => exact ⟨0,fun _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := pick_stable s x u (walk s x i)
      refine ⟨max k l,fun y hy => ?_⟩
      change after s (walk s x i) (pick s x (walk s x i)) =
        after s (walk s y i) (pick s y (walk s y i))
      rw [← hk y (agree_restrict hy (le_max_left _ _)),hl y (agree_restrict hy (le_max_right _ _))]
  obtain ⟨k,hk⟩ := stable n
  obtain ⟨l,hl⟩ := pick_stable s x u (walk s x n)
  refine ⟨max k l,fun y hy => ?_⟩
  unfold record
  rw [← hk y (agree_restrict hy (le_max_left _ _)),hl y (agree_restrict hy (le_max_right _ _))]

def Coincide (s : HistFn) (n : ℕ) (x y : Tape) :=
  ∀ j, record s x (Nat.pair 0 j) = record s y (Nat.pair n j)

def Apart (M : U) (s : HistFn) (n a b : ℕ) :=
  ∀ x y : R M, Fits a x.val → Fits b y.val → ¬ Coincide s n x.val y.val

theorem codeApart {s : HistFn} (hs : seqCode s ∈ M) {z : α → ℕ}
    (hn : Num T z) (ha : Num T x) (hb : Num T y) :
    D T (fun t => Apart M s (z t) (x t) (y t)) := by
  let B := Box.real Z
  let P := (T.prod B).prod B
  have u := (V.snd T B).up B
  have v := V.snd (T.prod B) B
  have j := Num.last P
  have n := ((hn.up B).up B).up (N Z)
  have e := sameBool (codeRecord hs (r:=fun t : ((α × R M) × R M) × ℕ => t.1.1.2.val)
      (u.up (N Z)) ((Num.const 0).pair j))
    (codeRecord hs (r:=fun t : ((α × R M) × R M) × ℕ => t.1.2.val) (v.up (N Z)) (n.pair j))
  have a := codeFits (r:=fun t : (α × R M) × R M => t.1.2.val) ((ha.up B).up B) u
  have b := codeFits (r:=fun t : (α × R M) × R M => t.2.val) ((hb.up B).up B) v
  exact D.each B (D.each B (a.imp (b.imp (D.each (N Z) e).not)))

theorem force_apart {s : HistFn} {n : ℕ} {x y : R M}
    (hx : Regular s x.val) (hy : Regular s y.val) (d : ¬ Coincide s n x.val y.val) :
    ∃ k, ∀ a b, k ≤ width a → k ≤ width b → Fits a x.val → Fits b y.val → Apart M s n a b := by
  obtain ⟨j,hj⟩ := not_forall.mp d
  obtain ⟨l,hl⟩ := record_stable _ _ hx (Nat.pair 0 j)
  obtain ⟨m,hm⟩ := record_stable _ _ hy (Nat.pair n j)
  refine ⟨max l m,fun a b ha hb ax by' u v au bv eq => hj ?_⟩
  have e : Agree (width a) x.val u.val := fun i hi => (ax i hi).trans (au i hi).symm
  have f : Agree (width b) y.val v.val := fun i hi => (by' i hi).trans (bv i hi).symm
  rw [hl _ (agree_restrict e (le_trans (le_max_left _ _) ha)),
    hm _ (agree_restrict f (le_trans (le_max_right _ _) hb))]
  exact eq j

end InternalRHead
