import HeadPackingLaw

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
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)

theorem codeTapeWord {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hk : Num T x) :
    V T (fun a => wordCode (tapePrefix (r a) (x a))) := by
  have v := codeTab hr.toBit hk
  have eq (a : α) : wordCode (tapePrefix (r a) (x a)) = prefixCode (tab (x a) (bit (r a))) := by
    rw [IU821Internal.prefix_code,prefix_tab]
    exact list_header _
  simp_rw [eq]
  exact v.header

def Wide (e : Numbering A) (l k : ℕ) :=
  k ≤ l ∧ ∀ i, (compressed e).num i < k → e.num i < l

theorem codeWide (e : Numbering A) (hl : Num T x) (hk : Num T y) :
    D T (fun a => Wide e (x a) (y a)) := by
  have i := V.snd T A.toBox
  have t := (compressed e).code.comp (f:=Prod.snd) i
  have u := e.code.comp (f:=Prod.snd) i
  exact (hk.le hl).and (D.each A.toBox ((t.lt (hk.up _)).imp (u.lt (hl.up _))))

theorem existsWide (e : Numbering A) (k : ℕ) : ∃ l, Wide e l k := by
  obtain ⟨n,hn⟩ := ((rows (compressed e) k).finite_toSet.image e.num).bddAbove
  exact ⟨max k (n+1),le_max_left _ _,fun i hi =>
    lt_max_of_lt_right (Nat.lt_succ_of_le (hn ⟨i,(mem_rows _ _ _).mpr hi,rfl⟩))⟩

variable [Infinite I]

theorem same_prefix (e : Numbering A) {l k : ℕ} (h : Wide e l k) {s : Samples A}
    {r : I → Tape} (hr : r ∈ cylinder e l s) :
    tapePrefix (packRows (denseEquiv e) r) k = tapePrefix (packM e s).val k := by
  unfold tapePrefix
  congr 1
  funext j
  have a := (Nat.left_le_pair j.val.unpair.1 j.val.unpair.2)
  have b := (Nat.right_le_pair j.val.unpair.1 j.val.unpair.2)
  rw [Nat.pair_unpair] at a b
  let i := (denseEquiv e).symm j.val.unpair.1
  have lt : (compressed e).num i < k := by
    change denseEquiv e ((denseEquiv e).symm j.val.unpair.1) < k
    rw [Equiv.apply_symm_apply]
    exact a.trans_lt j.isLt
  exact hr i (h.2 i lt) _ ((b.trans_lt j.isLt).trans_le h.1)

def bankTest (e : Numbering A) (B : ℕ → Basis) (n l : ℕ) (s : Samples A) :=
  ∃ k, Wide e l k ∧ B n (tapePrefix (packM e s).val k)

theorem bank_code (e : Numbering A) {B : ℕ → Basis} (hB : opensCode B ∈ M) :
    D ((N Z).prod ((N Z).prod (arrayBox A))) (fun t => bankTest e B t.1 t.2.1 t.2.2) := by
  let G := arrayBox A
  let P := (N Z).prod G
  let H := (N Z).prod P
  have n := (V.fst (N Z) P).up (N Z)
  have v := V.snd (N Z) P
  have l : Num H (fun t => t.2.1) := (V.fst (N Z) G).comp (r:=Prod.snd) v
  have u := (V.snd (N Z) G).comp (r:=Prod.snd) v
  have a := (pack_code e).comp (r:=fun t : ℕ × ℕ × Samples A => t.2.2) u
  have k := Num.last H
  have y := codeTapeWord (r:=fun t : (ℕ × ℕ × Samples A) × ℕ =>
    (packM e t.1.2.2).val) (a.up (N Z)) k
  have t := (n.pairing y).mem (V.const hB)
  have p := t.congr (q:=fun t : (ℕ × ℕ × Samples A) × ℕ =>
    B t.1.1 (tapePrefix (packM e t.1.2.2).val t.2)) fun _ => IU821Internal.opens_entry
  exact D.some (N Z) ((codeWide e (l.up (N Z)) k).and p)

theorem pack_opens (e : Numbering A) {E : ℕ → Set Tape} (h : openSequence M E) :
    ∃ w : Cover M, ∀ n, opens e w n = packRows (denseEquiv e) ⁻¹' E n := by
  obtain ⟨B,hB,he⟩ := h
  obtain ⟨w,hw,spec⟩ := (bank_code e hB).set
  refine ⟨⟨w,hw⟩,fun n => ?_⟩
  rw [he]
  ext r
  constructor
  · rintro ⟨l,s,p,hr⟩
    obtain ⟨⟨a,b,c⟩,⟨k,hk,m⟩,eq⟩ := (spec _).mp p
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_injective eq
    obtain ⟨e₃,e₄⟩ := ZFSet.pair_injective e₂
    obtain rfl := IU1082.nat_injective (show nat a = nat n from e₁)
    obtain rfl := IU1082.nat_injective (show nat b = nat l from e₃)
    obtain rfl := (maps A (reals Z)).inj (show (arrayBox A).c c = (arrayBox A).c s from e₄)
    refine ⟨tapePrefix (packM e c).val k,m,?_⟩
    unfold rawCylinder
    simp only [mem_ofPred_eq,RawBudgetGame.prefix_length]
    exact same_prefix e hk hr
  · rintro ⟨u,hu,t⟩
    obtain ⟨l,hl⟩ := existsWide e u.length
    obtain ⟨a,ha⟩ := approxCentre e r l
    have eq := same_prefix e hl ha
    change tapePrefix (packRows (denseEquiv e) r) u.length = u at t
    have bit : B n (tapePrefix (packM e (centre e a)).val u.length) := by rwa [← eq,t]
    exact ⟨l,centre e a,(spec _).mpr ⟨(n,l,centre e a),⟨u.length,hl,bit⟩,rfl⟩,ha⟩

end InternalRHead
