import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Uniform extraction from a scattered family. The proof uses countably
many possible finite extensions over each Baire-space cylinder. A bad
state resists every countable collection of finite equivariant slices.
An infinite descent of such states yields a single fiber containing a
nonempty subset without isolated points.
-/

noncomputable section
open Set Function MeasureTheory PiNat PolishSpace
open scoped Classical

namespace G53

universe u
variable {X : Type u} [MeasurableSpace X] {Y : Type}

namespace Scattered

/-- The Borel family can be presented on Baire space so each membership
test is closed. No equivariance of the presentation is required. -/
theorem presentation [StandardBorelSpace X] [Nonempty X] [Countable Y]
    (P : X → Set Y) (mb : ∀ y, MeasurableSet {x | y ∈ P x}) :
    ∃ f : (ℕ → ℕ) → X, Surjective f ∧ ∀ y, IsClosed {p | y ∈ P (f p)} := by
  let code : X → Y → Bool := fun x y => if y ∈ P x then true else false
  have hm : Measurable code := Measurable.of_eval fun y =>
    Measurable.ite (mb y) measurable_const measurable_const
  let := upgradeStandardBorel X
  obtain ⟨τ,_,hc,hτ⟩ := hm.exists_continuous
  obtain ⟨f,hf,sf⟩ := exists_nat_nat_continuous_surjective X
  refine ⟨f,sf,fun y => ?_⟩
  have q := isClosed_eq ((continuous_apply y).comp (hc.comp hf)) (continuous_const (y:=true))
  simpa [Function.comp_def,code] using q

structure Slice (C : ℕ → Y → Y → Prop) (P : X → Set Y) where
  val : X → Set Y
  fin : ∀ x, (val x).Finite
  mb : ∀ a, MeasurableSet {x | a ∈ val x}
  transport : ∀ x x' (e : Equiv.Perm Y),
    (∀ n a b, C n (e a) (e b) ↔ C n a b) → (∀ a, e a ∈ P x' ↔ a ∈ P x) →
      ∀ a, e a ∈ val x' ↔ a ∈ val x

variable {C : ℕ → Y → Y → Prop} {P : X → Set Y}

def Rest (U : Set (Slice C P)) (x : X) (a : Y) : Prop :=
  a ∈ P x ∧ ∀ A ∈ U, a ∉ A.val x

theorem restrict {U V : Set (Slice C P)} (h : U ⊆ V) {x : X} {a : Y}
    (r : Rest V x a) : Rest U x a :=
  ⟨r.1,fun A e => r.2 A (h e)⟩

theorem measurable_rest (mb : ∀ y, MeasurableSet {x | y ∈ P x})
    {U : Set (Slice C P)} (uc : U.Countable) (a : Y) :
    MeasurableSet {x | Rest U x a} := by
  have e : {x | Rest U x a} = {x | a ∈ P x} \ ⋃ A ∈ U, {x | a ∈ A.val x} := by
    ext x
    simp [Rest]
  rw [e]
  exact (mb a).diff (MeasurableSet.biUnion uc (fun A _ => A.mb a))

theorem transport_rest {U : Set (Slice C P)} {x x' : X} {e : Equiv.Perm Y}
    (pres : ∀ n a b, C n (e a) (e b) ↔ C n a b)
    (fix : ∀ a, e a ∈ P x' ↔ a ∈ P x) (a : Y) : Rest U x' (e a) ↔ Rest U x a := by
  unfold Rest
  simp only [fix,Slice.transport _ x x' e pres fix]

def isolate (U : Set (Slice C P)) (n : ℕ) (x : X) : Set Y :=
  {a | Rest U x a ∧ ∀ b, Rest U x b → C n a b → a = b}

/-- A single depth in the remainder gives a new finite covariant slice. -/
def layer [Countable Y]
    (fin : ∀ n, ∀ S : Set Y, (∀ a ∈ S, ∀ b ∈ S, C n a b → a = b) → S.Finite)
    (mb : ∀ y, MeasurableSet {x | y ∈ P x}) {U : Set (Slice C P)} (uc : U.Countable)
    (n : ℕ) : Slice C P where
  val := isolate U n
  fin x := fin n _ fun _ h _ k => h.2 _ k.1
  mb a := by
    let K := {b | C n a b ∧ a ≠ b}
    have e : {x | a ∈ isolate U n x} = {x | Rest U x a} \ ⋃ b ∈ K, {x | Rest U x b} := by
      ext x
      simp only [isolate,K,mem_ofPred_eq,mem_sdiff,mem_iUnion,exists_prop]
      constructor
      · rintro ⟨h,k⟩
        exact ⟨h,fun ⟨b,⟨r,t⟩,q⟩ => t (k b q r)⟩
      · rintro ⟨h,k⟩
        exact ⟨h,fun b q r => by_contra fun t => k ⟨b,⟨r,t⟩,q⟩⟩
    rw [e]
    exact (measurable_rest mb uc a).diff
      (MeasurableSet.biUnion (to_countable K) fun b _ => measurable_rest mb uc b)
  transport x x' e pres fix a := by
    have t := transport_rest (U:=U) pres fix
    constructor
    · rintro ⟨h,q⟩
      exact ⟨(t a).mp h,fun b hb c =>
        e.injective (q _ ((t b).mpr hb) ((pres n a b).mpr c))⟩
    · rintro ⟨h,q⟩
      refine ⟨(t a).mpr h,?_⟩
      intro b
      obtain ⟨z,rfl⟩ := e.surjective b
      exact fun hb c => congrArg e (q _ ((t z).mp hb) ((pres n a z).mp c))

/-- A bad state cannot have one of its marked points covered at each
realization by any fixed countable collection of slices. -/
def Bad (C : ℕ → Y → Y → Prop) (P : X → Set Y) (f : (ℕ → ℕ) → X)
    (n : ℕ) (p : ℕ → ℕ) (s : Finset Y) : Prop :=
  ∀ U : Set (Slice C P), U.Countable → ∃ q ∈ cylinder p n, ∀ a ∈ s, Rest U (f q) a

def Expand (C : ℕ → Y → Y → Prop) (n : ℕ) (s t : Finset Y) : Prop :=
  s ⊆ t ∧ ∀ a ∈ s, ∀ k ≤ n, ∃ b ∈ t, C k a b ∧ a ≠ b

theorem expand_rest {U : Set (Slice C P)} {s : Finset Y} {n : ℕ} {x : X}
    (h : ∀ a ∈ s, Rest U x a) (no : ∀ k, ∀ a ∈ s, a ∉ isolate U k x) :
    ∃ t : Finset Y, Expand C n s t ∧ ∀ a ∈ t, Rest U x a := by
  let I := ↥s × Fin (n+1)
  have z (i : I) : ∃ b, Rest U x b ∧ C i.2.val i.1.val b ∧ i.1.val ≠ b := by
    by_contra q
    apply no i.2.val i.1.val i.1.property
    exact ⟨h _ i.1.property,fun b hb c => by_contra fun ne => q ⟨b,hb,c,ne⟩⟩
  choose g hg using z
  let t := s ∪ Finset.univ.image g
  refine ⟨t,⟨Finset.subset_union_left,?_⟩,?_⟩
  · intro a ha k hk
    let i : I := (⟨a,ha⟩,⟨k,Nat.lt_succ_of_le hk⟩)
    exact ⟨g i,Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ i)),(hg i).2⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with e|e
    · exact h a e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    exact (hg i).1

variable {f : (ℕ → ℕ) → X}

/-- Combine every successful child cover into a countable collection.
Adding all single-depth slices of its remainder then covers the parent. -/
theorem extend_bad [Countable Y]
    (fin : ∀ n, ∀ S : Set Y, (∀ a ∈ S, ∀ b ∈ S, C n a b → a = b) → S.Finite)
    (mb : ∀ y, MeasurableSet {x | y ∈ P x}) {s : Finset Y} {n : ℕ} {p : ℕ → ℕ}
    (h : Bad C P f n p s) :
    ∃ t : Finset Y, ∃ p' ∈ cylinder p n, Expand C n s t ∧ Bad C P f (n+1) p' t := by
  by_contra fail
  have cover (t : Finset Y) (i : ℕ) : ∃ U : Set (Slice C P), U.Countable ∧
      (Expand C n s t → ¬∃ q ∈ cylinder (update p n i) (n+1), ∀ a ∈ t, Rest U (f q) a) := by
    by_cases e : Expand C n s t
    · have w : ¬Bad C P f (n+1) (update p n i) t :=
        fun a => fail ⟨t,_,update_mem_cylinder p n i,e,a⟩
      unfold Bad at w
      obtain ⟨U,w⟩ := not_forall.mp w
      obtain ⟨hc,hq⟩ := not_imp.mp w
      exact ⟨U,hc,fun _ => hq⟩
    · exact ⟨∅,countable_empty,fun h => (e h).elim⟩
  choose B bc br using cover
  let U := ⋃ t, ⋃ i, B t i
  have uc : U.Countable := countable_iUnion fun t => countable_iUnion (bc t)
  let V := U ∪ range (layer fin mb uc)
  have vc : V.Countable := uc.union (countable_range _)
  obtain ⟨q,hq,r⟩ := h V vc
  have rem : ∀ a ∈ s, Rest U (f q) a := fun a ha => restrict (subset_union_left) (r a ha)
  have no : ∀ k, ∀ a ∈ s, a ∉ isolate U k (f q) :=
    fun k a ha => (r a ha).2 (layer fin mb uc k) (.inr ⟨k,rfl⟩)
  obtain ⟨t,et,rt⟩ := expand_rest (n:=n) rem no
  rw [← iUnion_cylinder_update p n] at hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq
  have sub : B t i ⊆ U := fun _ b => mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨i,b⟩⟩
  exact br t i et ⟨q,hi,fun a ha => restrict sub (rt a ha)⟩

theorem no_bad_singleton [Countable Y]
    (fin : ∀ n, ∀ S : Set Y, (∀ a ∈ S, ∀ b ∈ S, C n a b → a = b) → S.Finite)
    (mb : ∀ y, MeasurableSet {x | y ∈ P x})
    (sc : ∀ x, ∀ S : Set Y, S ⊆ P x → S.Nonempty →
      ∃ a ∈ S, ∃ k, ∀ b ∈ S, C k a b → a = b)
    (closed : ∀ a, IsClosed {q | a ∈ P (f q)}) (a : Y) :
    ¬Bad C P f 0 (fun _ => 0) {a} := by
  intro h
  let Z := {v : ℕ × (ℕ → ℕ) × Finset Y // Bad C P f v.1 v.2.1 v.2.2}
  have step (v : Z) : ∃ w : Z, w.val.1 = v.val.1 + 1 ∧
      w.val.2.1 ∈ cylinder v.val.2.1 v.val.1 ∧ Expand C v.val.1 v.val.2.2 w.val.2.2 := by
    obtain ⟨t,p,r,e,u⟩ := extend_bad fin mb v.property
    exact ⟨⟨(_,p,t),u⟩,rfl,r,e⟩
  choose g lg cg eg using step
  let start : Z := ⟨(0,fun _ => 0,{a}),h⟩
  let seq : ℕ → Z := fun i => (g^[i]) start
  have e (i) : seq (i+1) = g (seq i) := by simp only [seq,iterate_succ',comp_apply]
  have L (i) : (seq i).val.1 = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [e,lg,ih]
  let p (i : ℕ) := (seq i).val.2.1
  let s (i : ℕ) := (seq i).val.2.2
  have bad (i) : Bad C P f i (p i) (s i) := by
    have b := (seq i).property
    rw [L] at b
    exact b
  have grow (i) : Expand C i (s i) (s (i+1)) := by
    have b := eg (seq i)
    rw [L] at b
    unfold s
    rw [e]
    exact b
  have mono : Monotone s := monotone_nat_of_le_succ fun i => (grow i).1
  let q (j : ℕ) := p (j+1) j
  have eq (j n : ℕ) (hn : j+1 ≤ n) : p n j = q j := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      have k := cg (seq n)
      rw [L] at k
      rw [← ih]
      unfold p
      rw [e]
      exact mem_cylinder_iff.mp k j h
  let S := ⋃ i, (s i : Set Y)
  have sub : S ⊆ P (f q) := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    by_contra hn
    obtain ⟨k,dk⟩ := exists_disjoint_cylinder (closed y) (x:=q) hn
    let N := max i k
    obtain ⟨u,hu,r⟩ := bad N ∅ countable_empty
    have hyN : y ∈ s N := mono (le_max_left i k) hi
    apply disjoint_left.mp dk (r _ hyN).1
    apply mem_cylinder_iff.mpr
    intro j hj
    have hN : j+1 ≤ N := lt_of_lt_of_le hj (le_max_right i k)
    exact (mem_cylinder_iff.mp hu j hN).trans (eq _ N hN)
  have ne : S.Nonempty := ⟨a,mem_iUnion.mpr ⟨0,Finset.mem_singleton_self a⟩⟩
  obtain ⟨y,hy,k,alone⟩ := sc _ S sub ne
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  have hyN : y ∈ s (max i k) := mono (le_max_left i k) hi
  obtain ⟨z,hz,c,d⟩ := (grow (max i k)).2 y hyN k (le_max_right i k)
  exact d (alone _ (mem_iUnion.mpr ⟨_,hz⟩) c)

end Scattered

open Scattered

/-- One common countable sequence of Borel finite families covers all
fibers, and every level is natural under all cylinder-preserving maps
which identify the fibers. -/
theorem scatter_cover [StandardBorelSpace X] [Countable Y] (C : ℕ → Y → Y → Prop)
    (fin : ∀ n, ∀ S : Set Y, (∀ x ∈ S, ∀ y ∈ S, C n x y → x = y) → S.Finite)
    (P : X → Set Y) (mb : ∀ y, MeasurableSet {x | y ∈ P x})
    (sc : ∀ x, ∀ S : Set Y, S ⊆ P x → S.Nonempty →
      ∃ y ∈ S, ∃ n, ∀ z ∈ S, C n y z → y = z) :
    ∃ F : ℕ → X → Set Y, (∀ i x, (F i x).Finite) ∧
      (∀ i y, MeasurableSet {x | y ∈ F i x}) ∧
      (∀ i x x' (e : Equiv.Perm Y), (∀ n a b, C n (e a) (e b) ↔ C n a b) →
        (∀ a, e a ∈ P x' ↔ a ∈ P x) → ∀ a, e a ∈ F i x' ↔ a ∈ F i x) ∧
      (∀ x a, a ∈ P x → ∃ i, a ∈ F i x) := by
  cases isEmpty_or_nonempty X with
  | inl em =>
    exact ⟨fun _ _ => ∅,fun _ _ => finite_empty,fun _ _ => by simp,
      fun _ _ _ _ _ _ _ => Iff.rfl,fun x => isEmptyElim x⟩
  | inr _ =>
    obtain ⟨f,sur,closed⟩ := presentation P mb
    have covers (a : Y) : ∃ U : Set (Slice C P), U.Countable ∧
        ∀ x, a ∈ P x → ∃ A ∈ U, a ∈ A.val x := by
      have h := no_bad_singleton fin mb sc closed a
      unfold Bad at h
      obtain ⟨U,w⟩ := not_forall.mp h
      obtain ⟨uc,r⟩ := not_imp.mp w
      refine ⟨U,uc,?_⟩
      intro x hx
      obtain ⟨q,rfl⟩ := sur x
      by_contra no
      apply r
      refine ⟨q,by simp [cylinder_zero],?_⟩
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨hx,fun A ha e => no ⟨A,ha,e⟩⟩
    choose U uc u using covers
    let B := layer (C:=C) fin mb (U:=∅) countable_empty 0
    let V := insert B (⋃ a, U a)
    have vc : V.Countable := (countable_iUnion uc).insert B
    obtain ⟨F,hF⟩ := vc.exists_eq_range (insert_nonempty _ _)
    refine ⟨fun i => (F i).val,fun i => (F i).fin,fun i => (F i).mb,
      fun i => (F i).transport,?_⟩
    intro x a ha
    obtain ⟨A,hA,h⟩ := u a x ha
    have t : A ∈ V := mem_insert_of_mem _ (mem_iUnion.mpr ⟨a,hA⟩)
    rw [hF] at t
    obtain ⟨i,rfl⟩ := t
    exact ⟨i,h⟩

end G53
