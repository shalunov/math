import IUYuClopenNumbers

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

open Encodable
local notation "R" => ActualTotalRecursiveIn

/-- All length-n prefix cells selected by a finite read. -/
def tiles (n : ℕ) (A : Tape → Prop) : ClopenCode :=
  ((Finset.range (2^n)).filter fun a => A a.testBit).image fun a => tapePrefix a.testBit n

def Reads (n : ℕ) (A : Tape → Prop) : Prop :=
  ∀ y z : Tape, (∀ i < n, y i = z i) → A y → A z

theorem tile_length {w : Word} {n : ℕ} {A : Tape → Prop} (hw : w ∈ tiles n A) :
    w.length = n := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
  exact prefix_length _ _

theorem prefix_eq {n : ℕ} {y z : Tape} (h : ∀ i < n, y i = z i) :
    tapePrefix y n = tapePrefix z n :=
  congrArg List.ofFn (funext fun i : Fin n => h i i.isLt)

theorem bit_cover (y : Tape) (n : ℕ) :
    ∃ a < 2^n, ∀ i < n, Nat.testBit a i = y i := by
  induction n with
  | zero => exact ⟨0,by simp,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    let b := if y n then 2^n ||| a else a
    refine ⟨b % 2^(n+1),Nat.mod_lt _ (by positivity),fun i hi => ?_⟩
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · simp only [b]
      cases h : y i <;> simp [Nat.testBit_lt_two_pow ha]
    · by_cases u : y n <;> simp [b,u,lt.ne',he i lt]

theorem tiles_mem {n : ℕ} {A : Tape → Prop} (hA : Reads n A) (y : Tape) :
    y ∈ (tiles n A).carrier ↔ A y := by
  rw [ClopenCode.carrier_mem]
  constructor
  · rintro ⟨w,hw,hy⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    refine hA a.testBit y (fun i hi => ?_) (Finset.mem_filter.mp ha).2
    have h := InvariantsUniversality.Chapter8.ClassHitTests.rawCylinder_at a.testBit n
    rw [h] at hy
    exact (PiNat.mem_cylinder_iff.mp hy i hi).symm
  · intro hy
    obtain ⟨a,ha,he⟩ := bit_cover y n
    exact ⟨_,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ha,hA y a.testBit (fun i hi => (he i hi).symm) hy⟩,rfl⟩,
      by simpa only [rawCylinder,mem_ofPred_eq,prefix_length] using (prefix_eq he).symm⟩

variable {O : Set (ℕ →. ℕ)} {n : ℕ → ℕ}
theorem tiles_r (A : ℕ → Tape → Prop) (hn : R O n)
    (h : Check O (fun p => A p.unpair.1 p.unpair.2.testBit)) :
    R O (fun k => encode (tiles (n k) (A k))) ∧ R O (fun k => (tiles (n k) (A k)).card) := by
  apply clopen_numbers (fun k => tiles (n k) (A k)) ((wordBound_r hn).sum (.const 1))
  · intro i w hw
    have hle := word_bound w
    rw [tile_length hw] at hle
    exact Nat.lt_succ_of_le hle
  · let F := fun p a : ℕ => A p.unpair.1 a.testBit ∧
      encode (tapePrefix a.testBit (n p.unpair.1)) = p.unpair.2
    have hs := h.reindex ((projL (ActualTotalRecursiveIn.left)).pair .right)
    simp only [Nat.unpair_pair] at hs
    have hF : Check O (fun q => F q.unpair.1 q.unpair.2) :=
      hs.and (.eq (prefix_r .right (hn.comp (projL .left))) (projR .left))
    apply (Check.ex (F:=F) (twoPow (hn.comp .left)) hF).congr
    intro p
    simp only [tiles,F,Function.comp_apply,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨a,ha,hA,he⟩
      exact ⟨_,⟨a,⟨ha,hA⟩,rfl⟩,he⟩
    · rintro ⟨_,⟨a,⟨ha,hA⟩,rfl⟩,he⟩
      exact ⟨a,ha,hA,he⟩

def seen (x : Tape) (e l n : ℕ) (y : Tape) : Prop :=
  ∃ i < n, ∃ t < n, Valid x t ∧ ∃ m < n, row t e (Nat.pair l i) (encode (tapePrefix y m))

variable {x : Tape} {e l j k : ℕ}

theorem seen_mono (h : j ≤ k) {y : Tape} (u : seen x e l j y) : seen x e l k y := by
  obtain ⟨i,hi,t,ht,v,m,hm,r⟩ := u
  exact ⟨i,hi.trans_le h,t,ht.trans_le h,v,m,hm.trans_le h,r⟩

theorem seen_reads (h : j ≤ k) : Reads k (seen x e l j) := by
  rintro y z hy ⟨i,hi,t,ht,v,m,hm,r⟩
  refine ⟨i,hi,t,ht,v,m,hm,?_⟩
  rwa [← prefix_eq (n:=m) (fun a ha => hy a ((ha.trans hm).trans_le h))]

theorem seen_r {d m a : ℕ → ℕ} (hd : R (tapeOracle x) d) (hm : R (tapeOracle x) m)
    (hn : R (tapeOracle x) n) (ha : R (tapeOracle x) a) :
    Check (tapeOracle x) (fun k => seen x (d k) (m k) (n k) (a k).testBit) := by
  unfold seen
  apply Check.ex hn
  apply Check.ex (hn.comp .left)
  apply Check.and (check_valid .right)
  apply Check.ex (hn.comp (projL .left))
  exact check_row (projR .left) (hd.comp (projL (projL .left)))
    (.pair (hm.comp (projL (projL .left))) (projR (projL .left)))
    (prefix_r (ha.comp (projL (projL .left))) .right)

def stage (x : Tape) (e l j : ℕ) := tiles j (seen x e l j)
def gap (x : Tape) (e l j k : ℕ) := tiles k fun y => seen x e l k y ∧ ¬ seen x e l j y

theorem stage_mem {y : Tape} : y ∈ (stage x e l j).carrier ↔ seen x e l j y :=
  tiles_mem (seen_reads le_rfl) _

theorem stage_mono (x : Tape) (e l : ℕ) : Monotone (fun k => (stage x e l k).carrier) :=
  fun _ _ h _ u => stage_mem.mpr (seen_mono h (stage_mem.mp u))

theorem gap_exact (x : Tape) (e l : ℕ) (h : j ≤ k) :
    (gap x e l j k).carrier = (stage x e l k).carrier \ (stage x e l j).carrier := by
  ext y
  rw [mem_sdiff,stage_mem,stage_mem]
  exact tiles_mem (fun a b u v =>
    ⟨seen_reads le_rfl a b u v.1,fun g => v.2 (seen_reads h b a (fun i hi => (u i hi).symm) g)⟩) _

theorem stage_r {d m : ℕ → ℕ} (hd : R (tapeOracle x) d) (hm : R (tapeOracle x) m)
    (hn : R (tapeOracle x) n) :
    R (tapeOracle x) (fun k => encode (stage x (d k) (m k) (n k))) ∧
    R (tapeOracle x) (fun k => (stage x (d k) (m k) (n k)).card) :=
  tiles_r (fun k => seen x (d k) (m k) (n k)) hn
    (seen_r (hd.comp .left) (hm.comp .left) (hn.comp .left) .right)

theorem gap_r (x : Tape) (e l : ℕ) :
    R (tapeOracle x) (fun p => encode (gap x e l p.unpair.1 p.unpair.2)) :=
  (tiles_r (fun k y => seen x e l k.unpair.2 y ∧ ¬ seen x e l k.unpair.1 y)
    ActualTotalRecursiveIn.right ((seen_r (.const e) (.const l) (projR .left) .right).and
      (seen_r (.const e) (.const l) (projL .left) .right).not)).1

theorem stages_exact (x : Tape) (c : Expr) (l : ℕ) :
    (⋃ k, (stage x (tag c) l k).carrier) = oracleEnumeratedLevel (denote (tapeNat x) c) l := by
  ext y
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨i,_,t,_,v,m,_,r⟩ := stage_mem.mp hk
    exact ⟨i,tapePrefix y m,(evaluates_denote _ _ _ _).mp ((records_exact _ _ _ _).mp ⟨t,v,r⟩),
      by simp [rawCylinder]⟩
  · rintro ⟨i,w,hp,hy⟩
    obtain ⟨t,v,r⟩ := (records_exact x c _ _).mpr ((evaluates_denote _ _ _ _).mpr hp)
    let k := i+t+w.length+1
    apply mem_iUnion.mpr
    refine ⟨k,stage_mem.mpr ⟨i,by unfold k; omega,t,by unfold k; omega,v,w.length,
      by unfold k; omega,?_⟩⟩
    change tapePrefix y w.length = w at hy
    rwa [hy]

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
