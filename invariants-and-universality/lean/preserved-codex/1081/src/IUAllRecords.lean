import IUAllRelations
import IUAllRead

/-!
# Finite parameters and single-step readback

The only numerical positions used as conditions come from the retained
prefix. A transition always acts on a subset of the forcing, with no test
on its status as a filter.
-/
set_option autoImplicit false
noncomputable section
namespace IU1081.Physical
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open StreamOps IU1071Corrected
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical

variable {M W U S : Z} {n : ℕ}

theorem finite_range {I : Type} [Finite I] (B : BoundedOps W) (v : I → Z)
    (hv : ∀ i, v i ∈ W) : ZFSet.range v ∈ W := by
  let _ := Fintype.ofFinite I
  let r (s : Finset I) := ZFSet.range fun i : ↥s => v i.val
  have sub (s : Finset I) : r s ∈ W := by
    induction s using Finset.induction_on with
    | empty =>
      have e : r ∅ = ∅ := ZFSet.ext fun z => by simp [r,ZFSet.mem_range]
      rw [e]
      simpa [nat] using nat_mem B 0
    | @insert i s _ ih =>
      have e : r (insert i s) = insert (v i) (r s) := by
        apply ZFSet.ext
        intro z
        simp only [r,ZFSet.mem_range,mem_insert_iff]
        constructor
        · rintro ⟨⟨j,hj⟩,rfl⟩
          rcases Finset.mem_insert.mp hj with rfl | h
          · exact .inl rfl
          · exact .inr ⟨⟨j,h⟩,rfl⟩
        · rintro (rfl | ⟨⟨j,hj⟩,rfl⟩)
          · exact ⟨⟨i,Finset.mem_insert_self _ _⟩,rfl⟩
          · exact ⟨⟨j,Finset.mem_insert_of_mem hj⟩,rfl⟩
      rw [e]
      exact Pool.insert_mem B.toGroundBase (hv i) ih
  have e : ZFSet.range v = r Finset.univ := by
    apply ZFSet.ext
    intro z
    unfold r
    rw [ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨i,Finset.mem_univ _⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,h⟩⟩
  rw [e]
  exact sub _

def tuple {I : Type} [Fintype I] (v : I → Z) : Z :=
  ZFSet.range fun i => pair (nat (Fintype.equivFin I i).val) (v i)

theorem tuple_iff {I : Type} [Fintype I] (B : BoundedOps W) (v : I → Z) :
    tuple v ∈ W ↔ ∀ i, v i ∈ W := by
  constructor
  · intro h i
    have hi : pair (nat (Fintype.equivFin I i).val) (v i) ∈ tuple v :=
      ZFSet.mem_range.mpr ⟨i,rfl⟩
    exact B.transitive.mem_trans (mem_insert_of_mem _ (mem_singleton.mpr rfl))
      (B.transitive.mem_trans (mem_insert_of_mem _ (mem_singleton.mpr rfl))
        (B.transitive.mem_trans hi h))
  · exact fun h => finite_range B _ fun i => B.toGroundBase.pair (nat_mem B _) (h i)

abbrev Tag := Bool × ℕ
abbrev Slot (n : ℕ) := (Fin n → Bool) × Fin 64
abbrev Index (n : ℕ) := Bool ⊕ Slot n

def code (a : Tag) : Z := pair (nat a.1.toNat) (nat a.2)

theorem code_mem (B : BoundedOps W) (a : Tag) : code a ∈ W :=
  B.toGroundBase.pair (nat_mem B _) (nat_mem B _)

theorem code_inj : Function.Injective code := by
  rintro ⟨d,i⟩ ⟨b,j⟩ h
  obtain ⟨hd,hi⟩ := pair_inj.mp h
  have e : d.toNat = b.toNat := nat_injective hd
  have f : i = j := nat_injective hi
  cases d <;> cases b <;> simp_all

def position (K : Fin n → Z) (a : Tag) (j : Fin n) : Bool ⊕ Z :=
  if j.val = 0 then .inl a.1
  else if j.val ≤ a.2 then .inl true
  else if j.val = a.2+1 then .inl false
  else .inr (K ⟨j.val-(a.2+2),by omega⟩)

def checkAt (A : Z) : Bool ⊕ Z → Prop
  | .inl b => b = true
  | .inr p => p ∈ A

def probe (U : Z) (a : Tag) (q : Bool ⊕ Z) (x : Z) : Prop :=
  ∃ A ∈ U, x = pair (code a) A ∧ checkAt A q

theorem probe_iff {A : Z} (hA : A ∈ U) (a : Tag) (q : Bool ⊕ Z) :
    probe U a q (pair (code a) A) ↔ checkAt A q := by
  constructor
  · rintro ⟨_,_,e,h⟩
    rwa [← (pair_inj.mp e).2] at h
  · exact fun h => ⟨A,hA,rfl,h⟩

variable (P : InternalForcing M) (e : ℕ → P.Conditions)
def points (n : ℕ) : Fin n → Z := fun i => (e i.val).val
def tape (a : Tag) (H : Set P.Conditions) :=
  taggedPhysicalRecord a.1 a.2 (setTape P e H)

theorem checkAt_iff (H : Set P.Conditions) (a : Tag) (j : Fin n) :
    checkAt (filterSet P H) (position (points P e n) a j) ↔ tape P e a H j.val = true := by
  obtain ⟨ones,stop,bits⟩ := unaryTaggedTail_valid (setTape P e H) a.2
  rcases j with ⟨_|j,hj⟩
  · rfl
  change _ ↔ unaryTaggedTail a.2 (setTape P e H) j = true
  simp only [position, Nat.succ_ne_zero, ↓reduceIte]
  split
  · rw [ones _ (by omega)]
    rfl
  split
  · have h : j = a.2 := by omega
    rw [h,stop]
    rfl
  · change (e (j+1-(a.2+2))).val ∈ filterSet P H ↔ _
    rw [mem_filterSet,← setTape_true P e,← bits]
    rw [show a.2 + 1 + (j + 1 - (a.2 + 2)) = j by omega]


variable (B : BoundedOps W) (hU : U ∈ W) (hS : S ∈ W)

include B hU hS in
theorem has_tag (a : Tag) :
    Inside W S S (fun x _ => ∃ A ∈ U, x = pair (code a) A) :=
  rel B hS hS [U,code a] (by simp [hU,code_mem B])
    ((Eb (arg 5) fun z => equal (arg 1) (pack (arg 6) z)) 0) (by decide) _ (fun _ _ _ => Iff.rfl)

include B hU hS in
theorem probe_inside (K : Fin n → Z) (hK : ∀ i, K i ∈ W) (a : Tag) (j : Fin n) :
    Inside W S S (fun x _ => probe U a (position K a j) x) := by
  have sub (q : Bool ⊕ Z) (hq : ∀ p, q = Sum.inr p → p ∈ W) :
      Inside W S S (fun x _ => probe U a q x) := by
    cases q with
    | inl b =>
      apply Inside.congr (Inside.intersect B hS hS (has_tag B hU hS a)
        (Inside.constant B hS hS (b = true)))
      intro x _ y _
      simp only [probe,checkAt]
      exact ⟨fun ⟨⟨A,h,e'⟩,r⟩ => ⟨A,h,e',r⟩,fun ⟨A,h,e',r⟩ => ⟨⟨A,h,e'⟩,r⟩⟩
    | inr p =>
      exact rel B hS hS [U,code a,p] (by simp [hU,code_mem B,hq p rfl])
        ((Eb (arg 5) fun z => both (equal (arg 1) (pack (arg 6) z)) (member (arg 7) z)) 0)
        (by decide) (fun x _ => probe U a (.inr p) x) (fun _ _ _ => Iff.rfl)
  apply sub
  intro p h
  unfold position at h
  split_ifs at h
  exact (Sum.inr.inj h) ▸ hK _


def output (C L A : Z) := ZFSet.sep (fun p => ∃ q ∈ A, pair p q ∈ L) C

theorem subset_filter (H : Set P.Conditions) : filterSet P H ⊆ P.carrier := by
  intro p hp
  obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hp
  exact q.val.property

theorem output_eq (L : Z) (H : Set P.Conditions) :
    output P.carrier L (filterSet P H) = filterSet P (readTable P L H) := by
  apply ZFSet.ext
  intro p
  rw [output,mem_sep]
  constructor
  · rintro ⟨hp,q,hq,h⟩
    exact (mem_filterSet P _ ⟨p,hp⟩).mpr
      ⟨⟨q,subset_filter P H hq⟩,(mem_filterSet P H _).mp hq,h⟩
  · intro hp
    have h := subset_filter P _ hp
    obtain ⟨q,hq,he⟩ := (mem_filterSet P _ ⟨p,h⟩).mp hp
    exact ⟨h,q.val,(mem_filterSet P H _).mpr hq,he⟩

def move (U C L : Z) (a b : Tag) (x y : Z) : Prop :=
  ∃ A ∈ U, ∃ D ∈ U, x = pair (code a) A ∧ y = pair (code b) D ∧
    ∀ p ∈ C, p ∈ D ↔ ∃ q ∈ A, pair p q ∈ L

include B hU hS in
theorem move_inside {C L : Z} (hC : C ∈ W) (hL : L ∈ W) (a b : Tag) :
    Inside W S S (move U C L a b) :=
  rel B hS hS [U,C,L,code a,code b] (by simp [hU,hC,hL,code_mem B])
    ((Eb (arg 5) fun A => Eb (arg 5) fun D =>
      both (equal (arg 1) (pack (arg 8) A)) (both (equal (arg 0) (pack (arg 9) D))
        (Ab (arg 6) fun p => equiv (member p D) (Eb A fun q => member (pack p q) (arg 7))))) 0)
    (by decide) (move U C L a b) (fun _ _ _ => Iff.rfl)

variable (hPower : ∀ z ∈ W, z ∈ U ↔ z ⊆ P.carrier)

include B hU hPower in
theorem next_mem (hC : P.carrier ∈ W) {L : Z} (hL : L ∈ W)
    {H : Set P.Conditions} (hh : filterSet P H ∈ U) :
    filterSet P (readTable P L H) ∈ U := by
  have ha := B.transitive.mem_trans hh hU
  have hm : output P.carrier L (filterSet P H) ∈ W :=
    B.transfer ((Eb (arg 1) fun q => member (pack (arg 0) q) (arg 2)) 0)
      (by decide) [filterSet P H,L] (by simp [ha,hL]) hC _ (fun _ _ => Iff.rfl)
  rw [output_eq] at hm
  exact (hPower _ hm).mpr (subset_filter P _)

include B hU hPower in
theorem move_iff (hC : P.carrier ∈ W) {L : Z} (hL : L ∈ W)
    {H : Set P.Conditions} (hh : filterSet P H ∈ U) (a a' b : Tag) (y : Z) :
    move U P.carrier L a' b (pair (code a) (filterSet P H)) y ↔
      a = a' ∧ y = pair (code b) (filterSet P (readTable P L H)) := by
  rw [← output_eq]
  constructor
  · rintro ⟨A,_,D,hD,hx,rfl,h⟩
    obtain ⟨eq,rfl⟩ := pair_inj.mp hx
    refine ⟨code_inj eq,congrArg _ (ZFSet.ext fun p => ?_)⟩
    rw [output,mem_sep]
    have sub := (hPower D (B.transitive.mem_trans hD hU)).mp hD
    exact ⟨fun hp => ⟨sub hp,(h _ (sub hp)).mp hp⟩,fun hp => (h _ hp.1).mpr hp.2⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨_,hh,_,?_,rfl,rfl,fun p hp => ?_⟩
    · rw [output_eq]
      exact next_mem P B hU hPower hC hL hh
    · rw [output,mem_sep,and_iff_right hp]


def record (a : Tag) (H : Set P.Conditions) := pair (code a) (filterSet P H)

def states (U : Z) := prod (prod ZFSet.omega ZFSet.omega) U

theorem record_mem {H : Set P.Conditions} (h : filterSet P H ∈ U) (a : Tag) :
    record P a H ∈ states U :=
  pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨nat_omega _,nat_omega _⟩,h⟩

def passes (U : Z) (K : Fin n → Z) (a : Tag) (p : Fin n → Bool) (x : Z) : Prop :=
  ∀ j, p j = true ↔ probe U a (position K a j) x

def step (U C : Z) (K : Fin n → Z) (L : Slot n → Z) (tag : Index n → Tag)
    (s : Fin 64) (x y : Z) : Prop :=
  ∃ i : Index n, ∃ p : Fin n → Bool, passes U K (tag i) p x ∧
    move U C (L (p,s)) (tag i) (tag (.inr (p,s))) x y

include B hU hS in
theorem step_inside {C : Z} {K : Fin n → Z} {L : Slot n → Z}
    (hC : C ∈ W) (hK : tuple K ∈ W) (hL : tuple L ∈ W) (tag : Index n → Tag)
    (s : Fin 64) : Inside W S S (step U C K L tag s) :=
  Inside.finite_ex B hS hS fun i : Index n =>
    Inside.finite_ex B hS hS fun p : Fin n → Bool =>
      Inside.intersect B hS hS
        (Inside.finite_all B hS hS fun j => Inside.bit B hS hS (p j)
          (probe_inside B hU hS K ((tuple_iff B _).mp hK) (tag i) j))
        (move_inside B hU hS hC ((tuple_iff B _).mp hL (p,s)) (tag i) (tag (.inr (p,s))))


def observed (a : Tag) (H : Set P.Conditions) : Fin n → Bool :=
  fun j => tape P e a H j.val

include B hU hPower in
theorem step_iff (hC : P.carrier ∈ W) {L : Slot n → Z} (hL : tuple L ∈ W)
    (tag : Index n → Tag) (s : Fin 64) {H : Set P.Conditions} (hh : filterSet P H ∈ U)
    (i : Index n) (y : Z) :
    step U P.carrier (points P e n) L tag s (record P (tag i) H) y ↔
      y = record P (tag (.inr (observed P e (tag i) H,s)))
        (readTable P (L (observed P e (tag i) H,s)) H) := by
  have eq (p : Fin n → Bool) :
      passes U (points P e n) (tag i) p (record P (tag i) H) ↔ p = observed P e (tag i) H := by
    unfold passes record
    simp only [probe_iff hh,checkAt_iff]
    exact ⟨fun h => funext fun j => Bool.eq_iff_iff.mpr (h j),by rintro rfl j; rfl⟩
  unfold step record
  simp only [move_iff P B hU hPower hC ((tuple_iff B _).mp hL _) hh]
  constructor
  · rintro ⟨j,p,hp,he,hy⟩
    rw [← he] at hp
    rwa [← (eq p).mp hp]
  · exact fun h => ⟨i,_,(eq _).mpr rfl,rfl,h⟩

def start (U : Z) (tag : Index n → Tag) (x y : Z) : Prop :=
  ∃ i j, Bool.xor (tag i).1 (tag j).1 = true ∧
    (∃ A ∈ U, x = pair (code (tag i)) A) ∧ ∃ A ∈ U, y = pair (code (tag j)) A


include B hU hS in
theorem start_inside (tag : Index n → Tag) : Inside W S S (start U tag) :=
  Inside.finite_ex B hS hS fun i : Index n =>
    Inside.finite_ex B hS hS fun j : Index n =>
      Inside.intersect B hS hS
        (Inside.constant B hS hS (Bool.xor (tag i).1 (tag j).1 = true))
        (Inside.intersect B hS hS (has_tag B hU hS (tag i))
          (rel B hS hS [U,code (tag j)] (by simp [hU,code_mem B])
            ((Eb (arg 5) fun z => equal (arg 0) (pack (arg 6) z)) 0)
            (by decide) (fun _ y => ∃ A ∈ U, y = pair (code (tag j)) A) (fun _ _ _ => Iff.rfl)))

theorem start_iff (tag : Index n → Tag) {G H : Set P.Conditions}
    (hg : filterSet P G ∈ U) (hh : filterSet P H ∈ U) (i j : Index n) :
    start U tag (record P (tag i) G) (record P (tag j) H) ↔
      Bool.xor (tag i).1 (tag j).1 = true := by
  constructor
  · rintro ⟨k,l,h,⟨_,_,e1⟩,_,_,e2⟩
    rwa [code_inj (pair_inj.mp e1).1,code_inj (pair_inj.mp e2).1]
  · exact fun h => ⟨i,j,h,⟨_,hg,rfl⟩,_,hh,rfl⟩

end IU1081.Physical
