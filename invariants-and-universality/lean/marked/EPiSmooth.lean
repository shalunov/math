module
public import EPiToken
public import BookLookup
public import ChartParameters
public import Mathlib.Logic.Encodable.Pi

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

set_option linter.style.haveILetI false

namespace InvariantsUniversality.EPiTrace

open CubeTrace

/-- Extend a heterogeneous finite prefix by its last value. -/
def extendPrefix {X : ℕ → Type*} {n : ℕ}
    (t : ∀ i : Fin n, X i.val) (u : X n) : ∀ i : Fin (n + 1), X i.val :=
  Fin.lastCases (motive := fun i => X i.val) u t

/-- The tested bit on a parent cylinder is nonmeager iff
it is nonmeager on at least one next-coordinate cylinder.
Neither Borelness nor Baireness is needed here. -/
theorem trace_iff_exists_succ {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    {f : (∀ j, X j) → JPCube.Cantor} (k : ℕ) {n : ℕ} [Countable (X n)]
    (t : ∀ i : Fin n, X i.val) :
    trace f k t ↔ ∃ u : X n, trace f k (extendPrefix t u) := by
  classical
  have hc : ∀ (x : ∀ i, X i) (u : X n),
      x ∈ actualCylinder (extendPrefix t u) ↔ x ∈ actualCylinder t ∧ x n = u := by
    intro x u
    constructor
    · intro h
      exact ⟨fun i => by simpa [extendPrefix] using h i.castSucc,
        by simpa [extendPrefix] using h (Fin.last n)⟩
    · rintro ⟨h,hu⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [extendPrefix] using hu
      · simpa [extendPrefix] using h j
  unfold trace
  rw [show {x | f x k = true} ∩ actualCylinder t =
      ⋃ u : X n, {x | f x k = true} ∩ actualCylinder (extendPrefix t u) by
    ext x
    constructor
    · rintro ⟨h,b⟩
      exact mem_iUnion.mpr ⟨x n,h,(hc x _).mpr ⟨b,rfl⟩⟩
    · intro h
      obtain ⟨u,h,b⟩ := mem_iUnion.mp h
      exact ⟨h,((hc x u).mp b).1⟩]
  constructor
  · intro h
    by_contra hn
    exact h (isMeagre_iUnion fun u => not_not.mp (fun hU => hn ⟨u,hU⟩))
  · rintro ⟨u,h⟩ hm
    exact h (hm.mono (subset_iUnion
      (fun v : X n => {x | f x k = true} ∩ actualCylinder (extendPrefix t v)) u))

end InvariantsUniversality.EPiTrace


namespace InvariantsUniversality.EPiTrace

open EPiToken

abbrev Row (B : Type*) (i : ℕ) := Level B (i+1)
abbrev Rows (B : Type*) (n : ℕ) := ∀ i : Fin (n+2), Row B i.val
abbrev Ind (n : ℕ) := Fin (n+1) → ℕ
abbrev Values (B : Type*) (n : ℕ) := ∀ i : Fin (n+1), Row B i.val
abbrev Bits (n : ℕ) := ℕ → Ind n → Bool

def rawPrefix {B : Type*} (x : Tower B) (n : ℕ) : Rows B n := fun i => x i.val

def evalTuple {B : Type*} {n : ℕ} (r : Rows B n) (j : Ind n) : Values B n :=
  fun i => r i.succ (j i)

def rowsValid {B : Type*} {n : ℕ} (r : Rows B n) : Prop :=
  ∀ i : Fin (n+1), r i.castSucc ∈ range (r i.succ) ∧
      ∀ j : ℕ, range (r i.succ j) = range (r i.castSucc)

def coherent {B : Type*} {n : ℕ} (r : Rows B n) (b : Bits n) : Prop :=
  ∀ (k : ℕ) (j l : Ind n), evalTuple r j = evalTuple r l → b k j = b k l

abbrev Token (B : Type*) (n : ℕ) :=
  {z : Rows B n × Bits n // rowsValid z.1 ∧ coherent z.1 z.2}

def positive {B : Type*} {n : ℕ} (z : Token B n) (k : ℕ) : Set (Values B n) :=
  {v | ∃ j, evalTuple z.val.1 j = v ∧ z.val.2 k j = true}

def compare {B : Type*} (n : ℕ) : Setoid (Token B n) where
  r a b := (∀ i, range (a.val.1 i) = range (b.val.1 i)) ∧
      (∀ k, positive a k = positive b k)
  iseqv := ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
    fun h => ⟨fun i => (h.1 i).symm,fun k => (h.2 k).symm⟩,
    fun h t => ⟨fun i => (h.1 i).trans (t.1 i), fun k => (h.2 k).trans (t.2 k)⟩⟩

theorem bit_eq_true_iff_mem_positive {B : Type*} {n : ℕ} (z : Token B n) (k : ℕ) (j : Ind n) :
    z.val.2 k j = true ↔ evalTuple z.val.1 j ∈ positive z k := by
  constructor
  · intro h
    exact ⟨j,rfl,h⟩
  · rintro ⟨l,hl,h⟩
    exact (z.property.2 k j l hl.symm).trans h

def chop {X : ℕ → Type*} {n : ℕ} (v : ∀ i : Fin (n+1), X i.val) :
    ∀ i : Fin n, X i.val := fun i => v i.castSucc

@[simp] theorem chop_extendPrefix {X : ℕ → Type*} {n : ℕ}
    (v : ∀ i : Fin n, X i.val) (u : X n) : chop (extendPrefix v u) = v := by
  funext i
  simp [chop,extendPrefix]

abbrev extendIndex {n : ℕ} (j : Ind n) (l : ℕ) : Ind (n+1) :=
  extendPrefix (X := fun _ => ℕ) j l

def pickRows {B : Type*} {n : ℕ} (z : Token B (n+1)) (w : Fin (n+2) → ℕ) :
    Rows B n := fun i => z.val.1 i.succ (w i)

theorem pickRows_range {B : Type*} {n : ℕ} (z : Token B (n+1)) (w : Fin (n+2) → ℕ) (i : Fin (n+2)) :
    range (pickRows z w i) = range (z.val.1 i.castSucc) :=
  (z.property.1 i).2 (w i)

theorem pickRows_valid {B : Type*} {n : ℕ} (z : Token B (n+1)) (w : Fin (n+2) → ℕ) :
    rowsValid (pickRows z w) := by
  intro i
  have he : range (pickRows z w i.succ) = range (z.val.1 i.castSucc.succ) :=
    pickRows_range z w i.succ
  have he' := pickRows_range z w i.castSucc
  refine ⟨?_,fun j => ?_⟩
  · rw [he]
    exact mem_range_self (w i.castSucc)
  · rw [he']
    obtain ⟨l,hl⟩ := he ▸ mem_range_self (f := pickRows z w i.succ) j
    rw [← hl]
    exact (z.property.1 i.castSucc).2 l

theorem lookupExists {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) (j : Ind n) (i : Fin (n+1)) :
    ∃ l, z.val.1 i.castSucc.succ l = evalTuple (pickRows z w) j i := by
  have he : range (pickRows z w i.succ) = range (z.val.1 i.castSucc.succ) :=
    pickRows_range z w i.succ
  apply (show evalTuple (pickRows z w) j i ∈ range (z.val.1 i.castSucc.succ) from ?_)
  rw [← he]
  exact mem_range_self (j i)

noncomputable def lookup {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) (j : Ind n) : Ind n := by
  classical
  exact fun i => Nat.find (lookupExists z w j i)

theorem lookup_spec {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) (j : Ind n) (i : Fin (n+1)) :
    z.val.1 i.castSucc.succ (lookup z w j i) = evalTuple (pickRows z w) j i := by
  classical
  exact Nat.find_spec (lookupExists z w j i)

theorem evalTuple_extend_chop {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) (j : Ind n) (l : ℕ) :
    chop (evalTuple z.val.1 (extendIndex (lookup z w j) l)) =
        evalTuple (pickRows z w) j := by
  funext i
  simpa [chop,evalTuple,extendPrefix] using lookup_spec z w j i

theorem evalTuple_last {B : Type*} {n : ℕ} (z : Token B (n+1)) (j : Ind (n+1)) :
    evalTuple z.val.1 j (Fin.last (n+1)) =
        z.val.1 (Fin.last (n+2)) (j (Fin.last (n+1))) := rfl

noncomputable def pickBits {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) : Bits n := by
  classical
  exact fun k j => if ∃ l, z.val.2 k (extendIndex (lookup z w j) l) = true
    then true else false

theorem pickBits_project {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) (k : ℕ) (j : Ind n) :
    pickBits z w k j = true ↔ evalTuple (pickRows z w) j ∈ chop '' positive z k := by
  classical
  rw [show pickBits z w k j = true ↔ ∃ l, z.val.2 k (extendIndex (lookup z w j) l) = true by
    simp [pickBits]]
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨_,⟨_,rfl,hl⟩,evalTuple_extend_chop z w j l⟩
  · rintro ⟨v,⟨t,rfl,ht⟩,hv⟩
    let l := t (Fin.last (n+1))
    have he : evalTuple z.val.1 (extendIndex (lookup z w j) l) = evalTuple z.val.1 t := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simp [evalTuple_last,extendPrefix,l]
      · exact congrFun ((evalTuple_extend_chop z w j l).trans hv.symm) a
    exact ⟨l,(z.property.2 k _ _ he).trans ht⟩

noncomputable def pickToken {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) : Token B n :=
  ⟨(pickRows z w,pickBits z w),pickRows_valid z w,fun k j l hj => by
    change pickBits z w k j = pickBits z w k l
    have h := (pickBits_project z w k j).trans (hj ▸ (pickBits_project z w k l).symm)
    generalize pickBits z w k j = bj at *
    generalize pickBits z w k l = bl at *
    cases bj <;> cases bl <;> simp_all⟩

theorem pickToken_positive {B : Type*} {n : ℕ} (z : Token B (n+1))
    (w : Fin (n+2) → ℕ) (k : ℕ) :
    positive (pickToken z w) k = chop '' positive z k := by
  ext v
  constructor
  · rintro ⟨j,rfl,hj⟩
    exact (pickBits_project z w k j).mp hj
  · rintro ⟨t,⟨j,rfl,hj⟩,rfl⟩
    have hv (i : Fin (n+1)) :
        chop (evalTuple z.val.1 j) i ∈ range (pickRows z w i.succ) := by
      rw [pickRows_range z w i.succ]
      exact mem_range_self (j i.castSucc)
    choose a ha using hv
    have he : evalTuple (pickRows z w) a = chop (evalTuple z.val.1 j) := funext ha
    exact ⟨a,he,(pickBits_project z w k a).mpr ⟨_,⟨j,rfl,hj⟩,he.symm⟩⟩

theorem token_ext_positive {B : Type*} {n : ℕ} {a b : Token B n}
    (hr : a.val.1 = b.val.1) (hp : ∀ k, positive a k = positive b k) : a = b := by
  apply Subtype.ext
  apply Prod.ext hr
  funext k j
  have h : a.val.2 k j = true ↔ b.val.2 k j = true := by
    rw [bit_eq_true_iff_mem_positive, bit_eq_true_iff_mem_positive, hr, hp k]
  generalize a.val.2 k j = u at *
  generalize b.val.2 k j = v at *
  cases u <;> cases v <;> simp_all

def indicesFromNat (n k : ℕ) : Fin (n+2) → ℕ :=
  (Encodable.decode k : Option (Fin (n+2) → ℕ)).getD (fun _ => 0)

theorem indicesFromNat_surjective (n : ℕ) : Surjective (indicesFromNat n) :=
  fun w => ⟨Encodable.encode w, by simp [indicesFromNat]⟩

noncomputable def next {B : Type*} (n : ℕ) (z : Token B (n+1)) (k : ℕ) : Token B n :=
  pickToken z (indicesFromNat n k)

theorem mem_range_next {B : Type*} {n : ℕ} (z : Token B (n+1)) (t : Token B n) :
    t ∈ range (next n z) ↔
      (∀ i : Fin (n+2), t.val.1 i ∈ range (z.val.1 i.succ)) ∧
      ∀ k, positive t k = chop '' positive z k := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨fun i => mem_range_self ((indicesFromNat n j) i),
      pickToken_positive z (indicesFromNat n j)⟩
  · rintro ⟨hr,hp⟩
    choose w hw using hr
    obtain ⟨j,rfl⟩ := indicesFromNat_surjective n w
    refine ⟨j,token_ext_positive (funext hw) ?_⟩
    exact fun k => (pickToken_positive z _ k).trans (hp k).symm

theorem next_invariant {B : Type*} {n : ℕ} {z v : Token B (n+1)}
    (h : compare (n+1) z v) : range (next n z) = range (next n v) := by
  ext t
  simp only [mem_range_next]
  constructor <;> rintro ⟨hr,hp⟩
  · exact ⟨fun i => h.1 i.succ ▸ hr i, fun k => (hp k).trans (congrArg (chop '' ·) (h.2 k))⟩
  · exact ⟨fun i => (h.1 i.succ).symm ▸ hr i,
      fun k => (hp k).trans (congrArg (chop '' ·) (h.2 k).symm)⟩

theorem standardLevel {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] (n : ℕ) :
    StandardBorelSpace (Level B n) := by
  induction n with
  | zero => exact (inferInstance : StandardBorelSpace B)
  | succ n ih =>
    change StandardBorelSpace (ℕ → Level B n)
    infer_instance

local instance {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] (n : ℕ) :
    StandardBorelSpace (Level B n) := standardLevel n

theorem measurableSet_range_eq {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableEq D] {f g : C → ℕ → D} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | range (f x) = range (g x)} := by
  rw [show {x | range (f x) = range (g x)} =
      (⋂ j : ℕ, ⋃ l : ℕ, {x | f x j = g x l}) ∩
      (⋂ j : ℕ, ⋃ l : ℕ, {x | g x j = f x l}) by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]
    constructor
    · intro h
      exact ⟨fun j => let ⟨l,hl⟩ := h ▸ mem_range_self (f := f x) j; ⟨l,hl.symm⟩,
        fun j => let ⟨l,hl⟩ := h.symm ▸ mem_range_self (f := g x) j; ⟨l,hl.symm⟩⟩
    · rintro ⟨h1,h2⟩
      apply Subset.antisymm
      · rintro _ ⟨j,rfl⟩
        obtain ⟨l,hl⟩ := h1 j
        exact ⟨l,hl.symm⟩
      · rintro _ ⟨j,rfl⟩
        obtain ⟨l,hl⟩ := h2 j
        exact ⟨l,hl.symm⟩]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun l =>
    measurableSet_eq_fun ((measurable_pi_apply j).comp hf) ((measurable_pi_apply l).comp hg)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun l =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp hg) ((measurable_pi_apply l).comp hf))

theorem measurableSet_mem_range {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableEq D] {f : C → D} {g : C → ℕ → D} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ∈ range (g x)} := by
  rw [show {x | f x ∈ range (g x)} = ⋃ j : ℕ, {x | g x j = f x} by ext x; simp]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun ((measurable_pi_apply j).comp hg) hf

theorem measurableSet_rowsValid {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (n : ℕ) : MeasurableSet {r : Rows B n | rowsValid r} := by
  rw [show {r : Rows B n | rowsValid r} =
    ⋂ i : Fin (n+1), {r | r i.castSucc ∈ range (r i.succ)} ∩
      (⋂ j : ℕ, {r | range (r i.succ j) = range (r i.castSucc)}) by ext r; simp [rowsValid]]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_mem_range (measurable_pi_apply i.castSucc) (measurable_pi_apply i.succ)).inter
    (MeasurableSet.iInter fun j => measurableSet_range_eq
      ((measurable_pi_apply j).comp (measurable_pi_apply i.succ))
      (measurable_pi_apply i.castSucc))

theorem measurable_evalTuple {B : Type*} [MeasurableSpace B] {n : ℕ} (j : Ind n) :
    Measurable (fun r : Rows B n => evalTuple r j) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (j i)).comp (measurable_pi_apply i.succ)

theorem measurableSet_coherent {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (n : ℕ) : MeasurableSet {z : Rows B n × Bits n | coherent z.1 z.2} := by
  rw [show {z : Rows B n × Bits n | coherent z.1 z.2} =
    ⋂ k : ℕ, ⋂ j : Ind n, ⋂ l : Ind n,
    {z | evalTuple z.1 j = evalTuple z.1 l}ᶜ ∪ {z | z.2 k j = z.2 k l} by
      ext z
      simp [coherent, imp_iff_not_or]]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun l => ?_
  exact (measurableSet_eq_fun ((measurable_evalTuple j).comp measurable_fst)
    ((measurable_evalTuple l).comp measurable_fst)).compl.union
    (measurableSet_eq_fun ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))
      ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp measurable_snd)))

theorem standardToken {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] (n : ℕ) :
    StandardBorelSpace (Token B n) :=
  ((measurableSet_rowsValid (B := B) n).preimage measurable_fst |>.inter
    (measurableSet_coherent (B := B) n)).standardBorel

private theorem measurable_varying {A D I : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {v : I → A → D} (hv : ∀ i, Measurable (v i))
    {i : A → I} (hi : Measurable i) : Measurable (fun x => v (i x) x) := by
  intro U hU
  rw [show (fun x => v (i x) x) ⁻¹' U = ⋃ k, {x | i x = k} ∩ (v k ⁻¹' U) by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨i x,rfl,hx⟩
    · intro hx
      obtain ⟨k,hik,h⟩ := mem_iUnion.mp hx
      change i x = k at hik
      simpa only [mem_preimage,hik] using h]
  exact MeasurableSet.iUnion fun k => (hi (measurableSet_singleton k)).inter (hv k hU)

theorem measurable_pickRows {B : Type*} [MeasurableSpace B] {n : ℕ} (w : Fin (n+2) → ℕ) :
    Measurable (fun z : Token B (n+1) => pickRows z w) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (w i)).comp
    ((measurable_pi_apply i.succ).comp (measurable_fst.comp measurable_subtype_coe))

theorem measurable_lookup {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    {n : ℕ} (w : Fin (n+2) → ℕ) (j : Ind n) (i : Fin (n+1)) :
    Measurable (fun z : Token B (n+1) => lookup z w j i) := by
  classical
  refine measurable_find (fun z => lookupExists z w j i) fun l => ?_
  exact measurableSet_eq_fun ((measurable_pi_apply l).comp
    ((measurable_pi_apply i.castSucc.succ).comp (measurable_fst.comp measurable_subtype_coe)))
    (((measurable_pi_apply i).comp (measurable_evalTuple j)).comp (measurable_pickRows w))

theorem measurable_pickBits {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    {n : ℕ} (w : Fin (n+2) → ℕ) : Measurable (fun z : Token B (n+1) => pickBits z w) := by
  classical
  refine measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun j => ?_
  change Measurable (fun z : Token B (n+1) =>
    if ∃ l, z.val.2 k (extendIndex (lookup z w j) l) = true then true else false)
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [show {z : Token B (n+1) | ∃ l, z.val.2 k (extendIndex (lookup z w j) l) = true} =
    ⋃ l : ℕ, {z | z.val.2 k (extendIndex (lookup z w j) l) = true} by ext z; simp]
  refine MeasurableSet.iUnion fun l => ?_
  have hi : Measurable (fun z : Token B (n+1) => extendIndex (lookup z w j) l) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [extendIndex,extendPrefix]
    · simpa [extendIndex, extendPrefix] using measurable_lookup w j a
  exact (measurable_varying (fun a => (measurable_pi_apply a).comp
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_subtype_coe))) hi)
    (measurableSet_singleton true)

theorem measurable_next {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (n : ℕ) : Measurable (next (B := B) n) :=
  measurable_pi_iff.mpr fun j =>
    ((measurable_pickRows (indicesFromNat n j)).prodMk
        (measurable_pickBits (indicesFromNat n j))).subtype_mk

open CubeTrace ChartTable

noncomputable def rawTrace {B : Type*} (x : EPiDomain B) (f : (ℕ → ℕ) → JPCube.Cantor)
    (n : ℕ) (hcoh : coherent (rawPrefix x.val n) (fun k j => traceBit f k j)) : Token B n :=
  ⟨(rawPrefix x.val n,fun k j => traceBit f k j),fun i => x.property i.val,hcoh⟩

@[simp] theorem evalTuple_trace_chop {B : Type*} (x : EPiDomain B) {n : ℕ}
    (j : Ind (n+1)) :
    chop (evalTuple (rawPrefix x.val (n+1)) j) =
        evalTuple (rawPrefix x.val n) (chop (X := fun _ => ℕ) j) := rfl

theorem trace_positive_project {B : Type*} (x : EPiDomain B)
    (f : (ℕ → ℕ) → JPCube.Cantor) {n : ℕ}
    (h : coherent (rawPrefix x.val n) (fun k j => traceBit f k j))
    (h' : coherent (rawPrefix x.val (n+1)) (fun k j => traceBit f k j)) (k : ℕ) :
    positive (rawTrace x f n h) k = chop '' positive (rawTrace x f (n+1) h') k := by
  ext v
  constructor
  · rintro ⟨j,rfl,hj⟩
    change traceBit f k j = true at hj
    obtain ⟨l,hl⟩ := (trace_iff_exists_succ (X := fun _ => ℕ) (f := f) k j).mp ((traceBit_true _ _ _).mp hj)
    refine ⟨_,⟨extendIndex j l,rfl,(traceBit_true _ _ _).mpr hl⟩,?_⟩
    change chop (evalTuple (rawPrefix x.val (n+1)) (extendIndex j l)) =
      evalTuple (rawPrefix x.val n) j
    rw [evalTuple_trace_chop x, show chop (X := fun _ => ℕ) (extendIndex j l) = j from chop_extendPrefix (X := fun _ => ℕ) j l]
  · rintro ⟨v,⟨t,rfl,ht⟩,rfl⟩
    change traceBit f k t = true at ht
    have he : extendIndex (chop (X := fun _ => ℕ) t) (t (Fin.last (n+1))) = t := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [extendIndex, extendPrefix, chop]
    refine ⟨chop (X := fun _ => ℕ) t,rfl,(traceBit_true _ _ _).mpr ?_⟩
    refine (trace_iff_exists_succ (X := fun _ => ℕ) (f := f) k (chop (X := fun _ => ℕ) t)).mpr
      ⟨t (Fin.last (n+1)),?_⟩
    change trace f k (extendIndex (chop (X := fun _ => ℕ) t) (t (Fin.last (n+1))))
    rw [he]
    exact (traceBit_true _ _ _).mp ht

theorem trace_occurs {B : Type*} (x : EPiDomain B)
    (f : (ℕ → ℕ) → JPCube.Cantor) {n : ℕ}
    (h : coherent (rawPrefix x.val n) (fun k j => traceBit f k j))
    (h' : coherent (rawPrefix x.val (n+1)) (fun k j => traceBit f k j)) :
    rawTrace x f n h ∈ range (next n (rawTrace x f (n+1) h')) :=
  (mem_range_next _ _).mpr ⟨fun i => (x.property i.val).1,trace_positive_project x f h h'⟩

theorem trace_next_guard {B : Type*} (x : EPiDomain B)
    (f : (ℕ → ℕ) → JPCube.Cantor) {n : ℕ}
    (h : coherent (rawPrefix x.val n) (fun k j => traceBit f k j))
    (h' : coherent (rawPrefix x.val (n+1)) (fun k j => traceBit f k j))
    {t : Token B n} (ht : t ∈ range (next n (rawTrace x f (n+1) h'))) :
    compare n (rawTrace x f n h) t := by
  obtain ⟨hr,hp⟩ := (mem_range_next _ _).mp ht
  refine ⟨fun i => ?_,fun k => (trace_positive_project x f h h' k).trans (hp k).symm⟩
  obtain ⟨j,hj⟩ := hr i
  exact ((x.property i.val).2 j).symm.trans (congrArg range hj)

theorem trace_residual_of_positive_lengths
    {f g : (ℕ → ℕ) → JPCube.Cantor} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ (n k : ℕ) (j : Ind n), trace f k j ↔ trace g k j) :
    ∀ᶠ z in residual (ℕ → ℕ), f z = g z := by
  refine (trace_iff_residual_eq hf hg).mp fun l k j => ?_
  cases l with
  | succ n => exact he n k j
  | zero =>
    rw [trace_iff_exists_succ (X := fun _ => ℕ) (f := f) k j,
      trace_iff_exists_succ (X := fun _ => ℕ) (f := g) k j]
    exact exists_congr fun u => he 0 k (extendPrefix (X := fun _ => ℕ) j u)

theorem epi_refl {B : Type*} (x : EPiDomain B) : epi x x := fun _ => rfl
theorem epi_symm {B : Type*} {x y : EPiDomain B} (h : epi x y) : epi y x := fun i => (h i).symm

theorem exists_matching_indices {B : Type*} {x y : EPiDomain B} (h : epi x y)
    {n : ℕ} (j : Ind n) :
    ∃ l : Ind n, evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l := by
  have hm (i : Fin (n+1)) : x.val (i.val+1) (j i) ∈ range (y.val (i.val+1)) :=
    h (i.val+1) ▸ mem_range_self (j i)
  choose l hl using hm
  exact ⟨l,funext fun i => (hl i).symm⟩

/-- Finite trace binding prior to the anchored-chart construction.
The four fields are exactly the local classifier and comparison properties;
no existence of table or of precursor rosters is assumed here. -/
structure TraceLabels {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    (E : Setoid P) (h : P → EPiDomain B) where
  label : ∀ p x, epi x (h p) → (ℕ → ℕ) → JPCube.Cantor
  joint : Measurable (fun v : P × (ℕ → ℕ) => label v.1 (h v.1) (epi_refl _) v.2)
  slice : ∀ p x a, Measurable (label p x a)
  transport : ∀ p x y (a : epi x (h p)) (b : epi y (h p)) (n k : ℕ) (j l : Ind n),
    evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l →
      (trace (label p x a) k j ↔ trace (label p y b) k l)
  sep : ∀ p q x (a : epi x (h p)) (b : epi x (h q)) z,
    label p x a z = label q x b z ↔ E p q

namespace TraceLabels
variable {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
  {E : Setoid P} {h : P → EPiDomain B} (s : TraceLabels E h)

def own (p : P) := s.label p (h p) (epi_refl _)

theorem ownCoherent (p : P) (n : ℕ) :
    coherent (rawPrefix (h p).val n) (fun k j => traceBit (s.own p) k j) := by
  intro k j l hj
  have he := s.transport p (h p) (h p) (epi_refl _) (epi_refl _) n k j l hj
  rw [← traceBit_true, ← traceBit_true] at he
  change traceBit (s.own p) k j = true ↔ traceBit (s.own p) k l = true at he
  change traceBit (s.own p) k j = traceBit (s.own p) k l
  generalize traceBit (s.own p) k j = a at *
  generalize traceBit (s.own p) k l = b at *
  cases a <;> cases b <;> simp_all

noncomputable def token (p : P) (n : ℕ) : Token B n :=
  rawTrace (h p) (s.own p) n (s.ownCoherent p n)

theorem token_measurable [StandardBorelSpace P] (hh : Measurable h) (n : ℕ) :
    Measurable (fun p => s.token p n) :=
  ((measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp
      (measurable_subtype_coe.comp hh)).prodMk
    (measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun j =>
      measurable_traceBit s.joint k j)).subtype_mk

theorem token_complete (hHom : ∀ p q, E p q → epi (h p) (h q)) (p q : P) :
    E p q ↔ ∀ n, compare n (s.token p n) (s.token q n) := by
  constructor
  · intro hE n
    have hpq := hHom p q hE
    have hbit (k : ℕ) (j l : Ind n)
        (hm : evalTuple (rawPrefix (h p).val n) j = evalTuple (rawPrefix (h q).val n) l) :
        trace (s.own p) k j ↔ trace (s.own q) k l := by
      have he : s.own p = s.label q (h p) hpq :=
        funext fun z => (s.sep p q (h p) (epi_refl _) hpq z).mpr hE
      change trace (s.own p) k j ↔ trace (s.label q (h q) (epi_refl _)) k l
      rw [he]
      exact s.transport q (h p) (h q) hpq (epi_refl _) n k j l hm
    refine ⟨fun i => hpq i.val,fun k => ?_⟩
    ext v
    constructor
    · rintro ⟨j,rfl,hj⟩
      obtain ⟨l,hl⟩ := exists_matching_indices hpq j
      exact ⟨l,hl.symm,(traceBit_true _ _ _).mpr ((hbit k j l hl).mp ((traceBit_true _ _ _).mp hj))⟩
    · rintro ⟨l,rfl,hl⟩
      obtain ⟨j,hj⟩ := exists_matching_indices (epi_symm hpq) l
      exact ⟨j,hj.symm,(traceBit_true _ _ _).mpr ((hbit k j l hj.symm).mpr ((traceBit_true _ _ _).mp hl))⟩
  · intro H
    have hpq : epi (h p) (h q) := fun i => (H i).1 ⟨i,by omega⟩
    have hh (n k : ℕ) (j : Ind n) : trace (s.own p) k j ↔ trace (s.label q (h p) hpq) k j := by
      obtain ⟨l,hl⟩ := exists_matching_indices hpq j
      have he := (H n).2 k
      have hT : trace (s.own p) k j ↔ trace (s.own q) k l := by
        rw [← traceBit_true, ← traceBit_true]
        change (s.token p n).val.2 k j = true ↔ (s.token q n).val.2 k l = true
        rw [bit_eq_true_iff_mem_positive,bit_eq_true_iff_mem_positive]
        change evalTuple (rawPrefix (h p).val n) j ∈ positive (s.token p n) k ↔
          evalTuple (rawPrefix (h q).val n) l ∈ positive (s.token q n) k
        rw [hl,he]
      exact hT.trans (s.transport q (h p) (h q) hpq (epi_refl _) n k j l hl).symm
    have hr := trace_residual_of_positive_lengths
      (s.slice p (h p) (epi_refl _)) (s.slice q (h p) hpq) hh
    obtain ⟨z,hz⟩ := (dense_of_mem_residual hr).nonempty
    exact (s.sep p q (h p) (epi_refl _) hpq z).mp hz

/-- The genuine EΠ stage languages, tags, category projection and full
predecessor lists bind directly to the abstract token endpoint. -/
theorem reduction (s : TraceLabels E h) [StandardBorelSpace P] [StandardBorelSpace B]
    (hh : Measurable h) (hHom : ∀ p q, E p q → epi (h p) (h q)) :
    ∃ f : P → EPiDomain Cantor, Measurable f ∧ ∀ p q, E p q ↔ epi (f p) (f q) := by
  let (n : ℕ) : StandardBorelSpace (Token B n) := standardToken n
  exact exists_reduction_to_epi_from_successor_lists E {
    compare := compare
    trueToken := s.token
    trueMeasurable := s.token_measurable hh
    next := next
    nextMeasurable := measurable_next
    complete := s.token_complete hHom
    nextInvariant := fun _ _ _ => next_invariant
    trueOccurs := fun _ p => trace_occurs _ (s.own p) _ _
    nextGuard := fun _ p _ => trace_next_guard _ (s.own p) _ _
  }

end TraceLabels

theorem epi_trans {B : Type*} {x y z : EPiDomain B} (h : epi x y) (j : epi y z) :
    epi x z := fun i => (h i).trans (j i)

theorem measurableSet_valid {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] :
    MeasurableSet {x : Tower B | valid x} := by
  rw [show {x : Tower B | valid x} =
    ⋂ i : ℕ, {x | x i ∈ range (x (i+1))} ∩
      (⋂ j : ℕ, {x | range (x (i+1) j) = range (x i)}) by ext x; simp [valid]]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_mem_range (measurable_pi_apply i) (measurable_pi_apply (i+1))).inter
    (MeasurableSet.iInter fun j => measurableSet_range_eq
      ((measurable_pi_apply j).comp (measurable_pi_apply (i+1))) (measurable_pi_apply i))

theorem standardEPi {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] :
    StandardBorelSpace (EPiDomain B) :=
  (measurableSet_valid (B := B)).standardBorel

theorem measurableSet_epi {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] :
    MeasurableSet {xy : EPiDomain B × EPiDomain B | epi xy.1 xy.2} := by
  rw [show {xy : EPiDomain B × EPiDomain B | epi xy.1 xy.2} =
    ⋂ i : ℕ, {xy | range (xy.1.val i) = range (xy.2.val i)} by ext xy; simp [epi]]
  exact MeasurableSet.iInter fun i => measurableSet_range_eq
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))

/-- The literal raw orbit is the product of the next-row rosters. -/
theorem eq_class_iff_entries {B : Type*} (x : EPiDomain B) (v : Tower B) :
    (∃ hv : valid v, epi ⟨v,hv⟩ x) ↔ ∀ i, v i ∈ range (x.val (i+1)) := by
  constructor
  · rintro ⟨hv,he⟩ i
    exact he (i+1) ▸ (hv i).1
  · intro hr
    have hs (i : ℕ) : range (v i) = range (x.val i) := by
      obtain ⟨j,hj⟩ := hr i
      rw [← hj]
      exact (x.property i).2 j
    have hv : valid v := by
      intro i
      refine ⟨(hs (i+1)).symm ▸ hr i,fun j => ?_⟩
      have hmem : v (i+1) j ∈ range (x.val (i+1)) :=
        hs (i+1) ▸ mem_range_self j
      obtain ⟨k,hk⟩ := hmem
      rw [← hk,hs i]
      exact (x.property i).2 k
    exact ⟨hv,hs⟩

def chartRaw {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) : Tower B :=
  fun i => x.val (i+1) (z i)

theorem chartRaw_valid {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) :
    valid (chartRaw x z) :=
  ((eq_class_iff_entries x (chartRaw x z)).mpr fun i => mem_range_self (z i)).choose

def chart {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) : EPiDomain B :=
  ⟨chartRaw x z,chartRaw_valid x z⟩

theorem chart_epi {B : Type*} (x : EPiDomain B) (z : ℕ → ℕ) : epi (chart x z) x :=
  fun i => (x.property i).2 (z i)

theorem measurable_chart {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {x : P → EPiDomain B} (hx : Measurable x) :
    Measurable (fun w : P × (ℕ → ℕ) => chart (x w.1) w.2) := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_varying (fun j => (measurable_pi_apply j).comp
      ((measurable_pi_apply (i+1)).comp (measurable_subtype_coe.comp (hx.comp measurable_fst))))
    ((measurable_pi_apply i).comp measurable_snd)

def RosterRow {B : Type*} (x : EPiDomain B) (i : ℕ) :=
  {r : Row B i // r ∈ range (x.val (i+1))}

instance {B : Type*} (x : EPiDomain B) (i : ℕ) : TopologicalSpace (RosterRow x i) := ⊥
instance {B : Type*} (x : EPiDomain B) (i : ℕ) : DiscreteTopology (RosterRow x i) := ⟨rfl⟩

def rosterVal {B : Type*} {x : EPiDomain B} {i : ℕ} (r : RosterRow x i) : Row B i := r.val

theorem rosterVal_injective {B : Type*} {x : EPiDomain B} {i : ℕ} :
    Injective (rosterVal (x := x) (i := i)) := fun _ _ h => Subtype.ext h

def rosterEnum {B : Type*} {x a : EPiDomain B} (h : epi a x) (i j : ℕ) : RosterRow x i :=
  ⟨a.val (i+1) j,h (i+1) ▸ mem_range_self j⟩

theorem rosterEnum_surjective {B : Type*} {x a : EPiDomain B} (h : epi a x) (i : ℕ) :
    Surjective (rosterEnum h i) := by
  intro r
  have hr : rosterVal r ∈ range (a.val (i+1)) := by
    rw [h (i+1)]
    exact r.property
  obtain ⟨j,hj⟩ := hr
  exact ⟨j,rosterVal_injective hj⟩

def rosterPoint {B : Type*} {x : EPiDomain B} (r : ∀ i, RosterRow x i) : EPiDomain B :=
  ⟨fun i => rosterVal (r i),
    ((eq_class_iff_entries x _).mpr fun i => (r i).property).choose⟩

theorem rosterPoint_epi {B : Type*} {x : EPiDomain B} (r : ∀ i, RosterRow x i) :
    epi (rosterPoint r) x :=
  ((eq_class_iff_entries x _).mpr fun i => (r i).property).choose_spec

theorem measurable_rosterPoint {B : Type*} [MeasurableSpace B] (x : EPiDomain B) :
    @Measurable (∀ i, RosterRow x i) (EPiDomain B) (borel _) inferInstance rosterPoint := by
  letI : MeasurableSpace (∀ i, RosterRow x i) := borel _
  letI : BorelSpace (∀ i, RosterRow x i) := ⟨rfl⟩
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun i => ?_
  letI : MeasurableSpace (RosterRow x i) := borel _
  letI : BorelSpace (RosterRow x i) := ⟨rfl⟩
  haveI : Countable (RosterRow x i) := (Set.countable_range (x.val (i+1))).to_subtype
  haveI : MeasurableSingletonClass (RosterRow x i) :=
    ⟨fun _ => (isOpen_discrete _).measurableSet⟩
  exact (measurable_of_countable (rosterVal (x := x) (i := i))).comp (continuous_apply i).measurable

open AnchorLookup HKLEmbedding

abbrev Compatible {P B : Type*} (h : P → EPiDomain B) :=
  {yp : EPiDomain B × P | epi yp.1 (h yp.2)}

def anchoredChart {P B : Type*} {h : P → EPiDomain B}
    (p : P) (x : EPiDomain B) (a : epi x (h p)) (z : ℕ → ℕ) : Compatible h :=
  ⟨(chart x z,p),epi_trans (chart_epi x z) a⟩

theorem measurable_anchoredChart {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {h : P → EPiDomain B} {x : P → EPiDomain B} (hx : Measurable x)
    (a : ∀ p, epi (x p) (h p)) :
    Measurable (fun v : P × (ℕ → ℕ) => anchoredChart v.1 (x v.1) (a v.1) v.2) :=
  ((measurable_chart hx).prodMk measurable_fst).subtype_mk

theorem measurable_anchoredSlice {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {h : P → EPiDomain B} (p : P) (x : EPiDomain B) (a : epi x (h p)) :
    Measurable (anchoredChart p x a) := by
  have hp : Measurable (fun z : (ℕ → ℕ) => (p,z)) := measurable_const.prodMk measurable_id
  exact (((measurable_chart (measurable_const : Measurable (fun _ : P => x))).comp hp).prodMk
    measurable_const).subtype_mk

theorem trace_anchored_transport {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {h : P → EPiDomain B} {c : Compatible h → JPCube.Cantor} (hc : Measurable c)
    (p : P) {x y : EPiDomain B} (a : epi x (h p)) (b : epi y (h p))
    (n k : ℕ) {j l : Ind n}
    (he : evalTuple (rawPrefix x.val n) j = evalTuple (rawPrefix y.val n) l) :
    trace (c ∘ anchoredChart p x a) k j ↔ trace (c ∘ anchoredChart p y b) k l := by
  letI : MeasurableSpace (∀ i, RosterRow x i) := borel _
  haveI : BorelSpace (∀ i, RosterRow x i) := ⟨rfl⟩
  let F (r : ∀ i, RosterRow x i) := c ⟨(rosterPoint r,p),epi_trans (rosterPoint_epi r) a⟩
  have hF : Measurable F :=
    hc.comp (((measurable_rosterPoint x).prodMk measurable_const).subtype_mk)
  let ex := rosterEnum (epi_refl x)
  let ey := rosterEnum (epi_trans b (epi_symm a))
  have hsx i : Surjective (ex i) := rosterEnum_surjective _ _
  have hsy i : Surjective (ey i) := rosterEnum_surjective _ _
  have ht : (fun i : Fin (n+1) => ex i.val (j i)) = (fun i : Fin (n+1) => ey i.val (l i)) :=
    funext fun i => rosterVal_injective (congrFun he i)
  change trace (F ∘ Pi.map ex) k j ↔ trace (F ∘ Pi.map ey) k l
  rw [trace_countable_chart ex hsx hF, trace_countable_chart ey hsy hF,ht]

/-- Full printed Edition VII mr:kz-epi, in Shani's literal tower syntax
with an arbitrary standard Borel base set of atoms for the input. -/
theorem exists_reduction_to_epi_of_smooth_fibers {P B : Type*}
    [MeasurableSpace P] [StandardBorelSpace P] [MeasurableSpace B] [StandardBorelSpace B]
    (E : Setoid P) (hE : MeasurableSet {p : P × P | E p.1 p.2})
    (h : P → EPiDomain B) (hh : Measurable h)
    (hHom : ∀ p q, E p q → epi (h p) (h q))
    (hsm : FiberSmooth {yp : EPiDomain B × P | epi yp.1 (h yp.2)} E) :
    ∃ f : P → EPiDomain Cantor, Measurable f ∧ ∀ p q, E p q ↔ epi (f p) (f q) := by
  let : StandardBorelSpace (EPiDomain B) := standardEPi
  have hS : MeasurableSet {yp : EPiDomain B × P | epi yp.1 (h yp.2)} :=
    measurableSet_epi.preimage (measurable_fst.prodMk (hh.comp measurable_snd))
  obtain ⟨c,hc,hsep⟩ := exists_anchored_classifier_of_smooth_fibers hS E E.iseqv hE hsm
  let s : TraceLabels E h := {
    label := fun p x a => c ∘ anchoredChart p x a
    joint := hc.comp (measurable_anchoredChart hh (fun _ => epi_refl _))
    slice := fun p x a => hc.comp (measurable_anchoredSlice p x a)
    transport := fun p _ _ a b n k _ _ => trace_anchored_transport hc p a b n k
    sep := fun p q x a b z => (hsep (anchoredChart p x a z) (anchoredChart q x b z)).trans
      ⟨fun e => e.2,fun e => ⟨rfl,e⟩⟩
  }
  exact s.reduction hh hHom

theorem positive_subset_iff {B : Type*} {n : ℕ} (a b : Token B n) (k : ℕ) :
    positive a k ⊆ positive b k ↔
      ∀ j, a.val.2 k j = true → ∃ l, evalTuple b.val.1 l = evalTuple a.val.1 j ∧ b.val.2 k l = true := by
  constructor
  · intro h j hj
    exact h ⟨j,rfl,hj⟩
  · rintro h v ⟨j,rfl,hj⟩
    exact h j hj

theorem measurableSet_positive_subset {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (n k : ℕ) :
    MeasurableSet {a : Token B n × Token B n | positive a.1 k ⊆ positive a.2 k} := by
  rw [show {a : Token B n × Token B n | positive a.1 k ⊆ positive a.2 k} =
      ⋂ j : Ind n, {a | a.1.val.2 k j = true}ᶜ ∪
        (⋃ l : Ind n, {a | evalTuple a.2.val.1 l = evalTuple a.1.val.1 j} ∩
          {a | a.2.val.2 k l = true}) by ext a; simp [positive_subset_iff,imp_iff_not_or]]
  have hBit (j : Ind n) : Measurable (fun z : Token B n => z.val.2 k j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_subtype_coe))
  have hEval (j : Ind n) : Measurable (fun z : Token B n => evalTuple z.val.1 j) :=
    (measurable_evalTuple j).comp (measurable_fst.comp measurable_subtype_coe)
  refine MeasurableSet.iInter fun j => ?_
  exact ((hBit j).comp measurable_fst (measurableSet_singleton true)).compl.union
    (MeasurableSet.iUnion fun l =>
      (measurableSet_eq_fun ((hEval l).comp measurable_snd) ((hEval j).comp measurable_fst)).inter
        ((hBit l).comp measurable_snd (measurableSet_singleton true)))

theorem measurableSet_compare {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (n : ℕ) : MeasurableSet {a : Token B n × Token B n | compare n a.1 a.2} := by
  rw [show {a : Token B n × Token B n | compare n a.1 a.2} =
    (⋂ i : Fin (n+2), {a | range (a.1.val.1 i) = range (a.2.val.1 i)}) ∩
    (⋂ k : ℕ, {a | positive a.1 k ⊆ positive a.2 k} ∩ {a | positive a.2 k ⊆ positive a.1 k}) by
    ext a
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    change (_ ∧ ∀ k, positive a.1 k = positive a.2 k) ↔ _
    exact and_congr_right fun _ => forall_congr' fun _ => ⟨fun h => ⟨h.le,h.ge⟩,fun h => Subset.antisymm h.1 h.2⟩]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun k => ?_)
  · exact measurableSet_range_eq
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)))
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))
  · exact (measurableSet_positive_subset (B := B) n k).inter
      ((measurableSet_positive_subset (B := B) n k).preimage (measurable_snd.prodMk measurable_fst))

end InvariantsUniversality.EPiTrace

#print axioms InvariantsUniversality.EPiTrace.measurableSet_compare
#print axioms InvariantsUniversality.EPiTrace.exists_reduction_to_epi_of_smooth_fibers
#print axioms InvariantsUniversality.EPiTrace.next_invariant
#print axioms InvariantsUniversality.EPiTrace.trace_occurs
#print axioms InvariantsUniversality.EPiTrace.trace_next_guard
#print axioms InvariantsUniversality.EPiTrace.trace_anchored_transport

end
