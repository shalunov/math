module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.EPiToken

universe u

abbrev Cantor := ℕ → Bool

/-- Shani Definition 4.7: level zero contains reals, the next level is
literal enumeration, and a tower row at n is a level-(n+1) value. -/
def Level (B : Type u) : ℕ → Type u
  | 0 => B
  | n+1 => ℕ → Level B n

@[instance_reducible] def levelMeasurable {B : Type*} (m : MeasurableSpace B) : (n : ℕ) → MeasurableSpace (Level B n)
  | 0 => m
  | n+1 => @MeasurableSpace.pi ℕ (fun _ => Level B n) (fun _ => levelMeasurable m n)

instance {B : Type*} [MeasurableSpace B] (n : ℕ) : MeasurableSpace (Level B n) :=
  levelMeasurable inferInstance n

abbrev Tower (B : Type*) := (n : ℕ) → Level B (n+1)

def valid {B : Type*} (f : Tower B) : Prop :=
  ∀ n, f n ∈ range (f (n+1)) ∧
    ∀ j : ℕ, range (f (n+1) j) = range (f n)

abbrev EPiDomain (B : Type*) := {f : Tower B // valid f}

def epi {B : Type*} (f g : EPiDomain B) : Prop :=
  ∀ n, range (f.val n) = range (g.val n)

/-- First display two already-present distinct child values. The other
even slots enumerate all children; the other odd slots encode bits by
repeating one of the displayed values. The range never gains a marker. -/
def taggedRow {B : Type*} (u v : B) (b : Cantor) (c : ℕ → B) : ℕ → B
  | 0 => u
  | 1 => v
  | n+2 => if n % 2 = 0 then c (n/2) else if b (n/2) then v else u

@[simp] theorem taggedRow_zero {B : Type*} (u v : B) (b : Cantor) (c : ℕ → B) :
    taggedRow u v b c 0 = u := rfl

@[simp] theorem taggedRow_one {B : Type*} (u v : B) (b : Cantor) (c : ℕ → B) :
    taggedRow u v b c 1 = v := rfl

@[simp] theorem taggedRow_even {B : Type*} (u v : B) (b : Cantor) (c : ℕ → B) (j : ℕ) :
    taggedRow u v b c (2*j+2) = c j := by
  have hm : (2*j)%2 = 0 := by omega
  have hd : (2*j)/2 = j := by omega
  simp [taggedRow,hm,hd]

@[simp] theorem taggedRow_odd {B : Type*} (u v : B) (b : Cantor) (c : ℕ → B) (j : ℕ) :
    taggedRow u v b c (2*j+3) = if b j then v else u := by
  have hd : (2*j+1)/2 = j := by omega
  change taggedRow u v b c ((2*j+1)+2) = _
  simp [taggedRow,hd]

theorem taggedRow_range {B : Type*} {u v : B} {b : Cantor} {c : ℕ → B}
    (hu : u ∈ range c) (hv : v ∈ range c) :
    range (taggedRow u v b c) = range c := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j,rfl⟩
    cases j with
    | zero => exact hu
    | succ j =>
      cases j with
      | zero => exact hv
      | succ j =>
        change (if j % 2 = 0 then c (j/2) else if b (j/2) then v else u) ∈ range c
        split
        · exact mem_range_self _
        · split
          · exact hv
          · exact hu
  · rintro _ ⟨j,rfl⟩
    exact ⟨2*j+2,taggedRow_even u v b c j⟩

theorem taggedRow_reflects_code {B : Type*} {u v u' v' : B} {b b' : Cantor} {c c' : ℕ → B}
    (hne : u ≠ v) (h : taggedRow u v b c = taggedRow u' v' b' c') :
    b = b' := by
  have hu : u = u' := congrFun h 0
  have hv : v = v' := congrFun h 1
  subst u'; subst v'
  funext j
  have he := congrFun h (2*j+3)
  rw [taggedRow_odd,taggedRow_odd] at he
  cases hb : b j <;> cases hb' : b' j <;> simp_all

theorem measurable_taggedRow {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {u v : P → B} {b : P → Cantor} {c : P → ℕ → B}
    (hu : Measurable u) (hv : Measurable v) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun p => taggedRow (u p) (v p) (b p) (c p)) := by
  classical
  refine measurable_pi_iff.mpr fun j => ?_
  cases j with
  | zero => exact hu
  | succ j =>
    cases j with
    | zero => exact hv
    | succ j =>
      by_cases h : j % 2 = 0
      · simpa only [taggedRow,ite_eq_left h,Function.comp_def] using (measurable_pi_apply (j/2)).comp hc
      · simp only [taggedRow,ite_eq_right h]
        exact Measurable.ite (((measurable_pi_apply (j/2)).comp hb) (measurableSet_singleton true)) hv hu

/-- Existing Borel lists suffice in place of the effective PCP hypothesis.
The list at an upper token need not exhaust an entire lower comparison
class, only its chosen predecessor set. -/
structure Presentation {P : Type*} [MeasurableSpace P]
    (E : Setoid P) (Z : ℕ → Type*) [∀ n, MeasurableSpace (Z n)] where
  compare : ∀ n, Setoid (Z n)
  trueToken : P → ∀ n, Z n
  trueMeasurable : ∀ n, Measurable (fun p => trueToken p n)
  next : ∀ n, Z (n+1) → ℕ → Z n
  nextMeasurable : ∀ n, Measurable (next n)
  complete : ∀ p q, E p q ↔ ∀ n, compare n (trueToken p n) (trueToken q n)
  nextInvariant : ∀ n s t, compare (n+1) s t → range (next n s) = range (next n t)
  trueOccurs : ∀ n p, trueToken p n ∈ range (next n (trueToken p (n+1)))
  nextGuard : ∀ n p t, t ∈ range (next n (trueToken p (n+1))) → compare n (trueToken p n) t

noncomputable def clones {Z : ℕ → Type*} (dec : ∀ n, Z (n+1) → ℕ → Z n)
    (tag : ∀ n, Z n × ℕ → Cantor) : (n : ℕ) → Z n × ℕ → Level Cantor n
  | 0, z => tag 0 z
  | n+1, z =>
    taggedRow (clones dec tag n (dec n z.1 0,0)) (clones dec tag n (dec n z.1 0,1))
      (tag (n+1) z)
      (fun j => clones dec tag n (dec n z.1 (Nat.unpair j).1,(Nat.unpair j).2))

theorem clones_injective {Z : ℕ → Type*} (dec : ∀ n, Z (n+1) → ℕ → Z n)
    {tag : ∀ n, Z n × ℕ → Cantor} (hi : ∀ n, Injective (tag n)) :
    ∀ n, Injective (clones dec tag n) := by
  intro n
  induction n with
  | zero => exact hi 0
  | succ n ih =>
    intro x y h
    apply hi (n+1)
    have hne : clones dec tag n (dec n x.1 0,0) ≠ clones dec tag n (dec n x.1 0,1) := by
      intro hh
      exact Nat.zero_ne_one (congrArg Prod.snd (ih hh))
    exact taggedRow_reflects_code hne h

theorem clones_range {Z : ℕ → Type*} (dec : ∀ n, Z (n+1) → ℕ → Z n)
    (tag : ∀ n, Z n × ℕ → Cantor) (n : ℕ) (z : Z (n+1) × ℕ) :
    range (clones dec tag (n+1) z) =
      clones dec tag n '' (range (dec n z.1) ×ˢ univ) := by
  let c (j : ℕ) := clones dec tag n (dec n z.1 (Nat.unpair j).1,(Nat.unpair j).2)
  have hc (j k : ℕ) : c (Nat.pair j k) = clones dec tag n (dec n z.1 j,k) := by
    rw [show c (Nat.pair j k) =
      clones dec tag n (dec n z.1 (Nat.unpair (Nat.pair j k)).1,(Nat.unpair (Nat.pair j k)).2) from rfl,
      Nat.unpair_pair]
  change range (taggedRow _ _ _ c) = _
  rw [taggedRow_range (⟨Nat.pair 0 0,hc 0 0⟩) (⟨Nat.pair 0 1,hc 0 1⟩)]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j,rfl⟩
    exact ⟨⟨dec n z.1 (Nat.unpair j).1,(Nat.unpair j).2⟩,⟨mem_range_self _,mem_univ _⟩,rfl⟩
  · rintro _ ⟨⟨t,k⟩,⟨⟨j,rfl⟩,_⟩,rfl⟩
    exact ⟨Nat.pair j k,hc j k⟩

theorem clones_measurable {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    {dec : ∀ n, Z (n+1) → ℕ → Z n} {tag : ∀ n, Z n × ℕ → Cantor}
    (hd : ∀ n, Measurable (dec n)) (ht : ∀ n, Measurable (tag n)) :
    ∀ n, Measurable (clones dec tag n) := by
  intro n
  induction n with
  | zero => exact ht 0
  | succ n ih =>
    have hEval (j : ℕ) :
        Measurable (fun z : Z (n+1) × ℕ => dec n z.1 j) :=
      (measurable_pi_apply j).comp ((hd n).comp measurable_fst)
    exact measurable_taggedRow (ih.comp ((hEval 0).prodMk measurable_const))
      (ih.comp ((hEval 0).prodMk measurable_const)) (ht (n+1))
      (measurable_pi_iff.mpr fun k => ih.comp ((hEval (Nat.unpair k).1).prodMk measurable_const))

/-- The successor-list form needed in the book's EΠ smooth-fiber proof.
Every genuine lower row occurs above, and every upper-row entry enumerates
exactly the same lower roster. The decoding uses no effective notions
and places no closure or saturation requirement on the lower token sets. -/
theorem exists_reduction_to_epi_from_successor_lists {P : Type*} [MeasurableSpace P]
    (E : Setoid P) {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    [∀ n, StandardBorelSpace (Z n)] (s : Presentation E Z) :
    ∃ f : P → EPiDomain Cantor, Measurable f ∧
      ∀ p q, E p q ↔ epi (f p) (f q) := by
  classical
  choose tag hTag hInj using fun n =>
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Z n × ℕ)
  let enc := clones s.next tag
  have hEnc (n : ℕ) : Injective (enc n) := clones_injective s.next hInj n
  have hEncM (n : ℕ) : Measurable (enc n) := clones_measurable s.nextMeasurable hTag n
  let row (p : P) (n : ℕ) : Level Cantor (n+1) := enc (n+1) (s.trueToken p (n+1),0)
  let T (p : P) (n : ℕ) := range (s.next n (s.trueToken p (n+1)))
  have hRange (p : P) (n : ℕ) :
      range (row p n) = enc n '' (T p n ×ˢ univ) :=
    clones_range s.next tag n _
  have hValid (p : P) : valid (row p) := by
    intro n
    refine ⟨?_,?_⟩
    · rw [hRange]
      exact ⟨(s.trueToken p (n+1),0),⟨s.trueOccurs (n+1) p,mem_univ _⟩,rfl⟩
    · intro j
      have hj : row p (n+1) j ∈ enc (n+1) '' (T p (n+1) ×ˢ univ) :=
        (hRange p (n+1)) ▸ mem_range_self j
      obtain ⟨⟨z,k⟩,⟨hz,_⟩,he⟩ := hj
      rw [← he,clones_range s.next tag n (z,k),hRange]
      have ht := s.nextInvariant n _ _ (s.nextGuard (n+1) p z hz)
      rw [← ht]
  let f (p : P) : EPiDomain Cantor := ⟨row p,hValid p⟩
  have hf : Measurable f :=
    (measurable_pi_iff.mpr fun n =>
      (hEncM (n+1)).comp ((s.trueMeasurable (n+1)).prodMk measurable_const)).subtype_mk
  refine ⟨f,hf,fun p q => ⟨?_,?_⟩⟩
  · intro hpq n
    change range (row p n) = range (row q n)
    rw [hRange,hRange]
    have hT : T p n = T q n := s.nextInvariant n _ _ ((s.complete p q).mp hpq (n+1))
    rw [hT]
  · intro hpq
    refine (s.complete p q).mpr fun n => ?_
    have hEq : range (row p n) = range (row q n) := hpq n
    rw [hRange,hRange] at hEq
    have hm : enc n (s.trueToken q n,0) ∈ enc n '' (T q n ×ˢ univ) :=
      ⟨_,⟨s.trueOccurs n q,mem_univ _⟩,rfl⟩
    obtain ⟨z,hz,he⟩ := hEq.symm ▸ hm
    have hh : z = (s.trueToken q n,0) := (hEnc n) he
    have heq : z.1 = s.trueToken q n := congrArg Prod.fst hh
    have hMem : s.trueToken q n ∈ T p n := heq ▸ hz.1
    exact s.nextGuard n p _ hMem

end InvariantsUniversality.EPiToken
end
