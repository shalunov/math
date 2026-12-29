module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Borel finite classes, saturation, paths and bounded components
-/

/-! ## Base -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {I : Type*}

def Borel (p : X → Prop) : Prop := MeasurableSet {x | p x}

theorem Borel.congr {p q : X → Prop} (h : Borel p) (e : ∀ x, p x ↔ q x) : Borel q :=
  funext (fun x => propext (e x)) ▸ h

theorem Borel.comp {p : Y → Prop} (h : Borel p) {f : X → Y} (hf : Measurable f) :
    Borel (fun x => p (f x)) := hf h

theorem Borel.and {p q : X → Prop} (hp : Borel p) (hq : Borel q) :
    Borel (fun x => p x ∧ q x) := MeasurableSet.inter hp hq

theorem Borel.or {p q : X → Prop} (hp : Borel p) (hq : Borel q) :
    Borel (fun x => p x ∨ q x) := MeasurableSet.union hp hq

theorem Borel.not {p : X → Prop} (hp : Borel p) :
    Borel (fun x => ¬p x) := MeasurableSet.compl hp

theorem Borel.imp {p q : X → Prop} (hp : Borel p) (hq : Borel q) :
    Borel (fun x => p x → q x) := (hp.not.or hq).congr fun _ => or_iff_not_imp_left.trans
      (by simp)

theorem Borel.iff {p q : X → Prop} (hp : Borel p) (hq : Borel q) :
    Borel (fun x => p x ↔ q x) := ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

theorem borel_all [Countable I] {p : I → X → Prop} (h : ∀ i, Borel (p i)) :
    Borel (fun x => ∀ i, p i x) := by
  unfold Borel
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

theorem borel_ex [Countable I] {p : I → X → Prop} (h : ∀ i, Borel (p i)) :
    Borel (fun x => ∃ i, p i x) := by
  unfold Borel
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

theorem borel_const (p : Prop) : Borel (fun _ : X => p) := by
  by_cases hp : p <;> simp [Borel, hp]

def BorelRel (R : X → X → Prop) : Prop := Borel (fun z : X × X => R z.1 z.2)

theorem BorelRel.pull {R : X → X → Prop} (h : BorelRel R)
    {f g : Y → X} (hf : Measurable f) (hg : Measurable g) :
    Borel (fun y => R (f y) (g y)) := Borel.comp h (hf.prodMk hg)

theorem borel_equal [StandardBorelSpace X] : BorelRel (Eq : X → X → Prop) :=
  measurableSet_eq_fun measurable_fst measurable_snd

structure FiniteBorel (R : X → X → Prop) : Prop where
  equiv : Equivalence R
  borel : BorelRel R
  finite : ∀ x, {y | R x y}.Finite

/-- Increasing exhaustion by Borel equivalence relations with finite classes.
No measure, category exception or eventual-a.e. convention enters this definition. -/
def Hyperfinite (E : X → X → Prop) : Prop :=
  ∃ F : ℕ → X → X → Prop, (∀ n, FiniteBorel (F n)) ∧
    (∀ n x y, F n x y → F (n+1) x y) ∧
    (∀ x y, E x y ↔ ∃ n, F n x y)

theorem Hyperfinite.borel {E : X → X → Prop} (h : Hyperfinite E) : BorelRel E := by
  obtain ⟨F, hF, _, e⟩ := h
  exact (borel_ex fun n => (hF n).borel).congr fun z => (e z.1 z.2).symm

theorem Hyperfinite.equiv {E : X → X → Prop} (h : Hyperfinite E) : Equivalence E := by
  obtain ⟨F, hF, mono, e⟩ := h
  have lift : ∀ {n m}, n ≤ m → ∀ x y, F n x y → F m x y := by
    intro n m hnm
    induction hnm with
    | refl => exact fun _ _ h => h
    | step _ ih => exact fun x y h => mono _ x y (ih x y h)
  refine ⟨fun x => (e x x).mpr ⟨0, (hF 0).equiv.refl x⟩, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨n, hn⟩ := (e x y).mp hxy
    exact (e y x).mpr ⟨n, (hF n).equiv.symm hn⟩
  · intro x y z hxy hyz
    obtain ⟨n, hn⟩ := (e x y).mp hxy
    obtain ⟨m, hm⟩ := (e y z).mp hyz
    exact (e x z).mpr ⟨max n m, (hF _).equiv.trans
      (lift (le_max_left n m) x y hn) (lift (le_max_right n m) y z hm)⟩

theorem Hyperfinite.of_eventual {E : X → X → Prop} (F : ℕ → X → X → Prop)
    (hF : ∀ n, FiniteBorel (F n))
    (inside : ∀ n x y, F n x y → E x y)
    (capture : ∀ x y, E x y → ∃ m, ∀ n ≥ m, F n x y) :
    Hyperfinite E := by
  let R (m : ℕ) (x y : X) := ∀ n ≥ m, F n x y
  refine ⟨R, fun m => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨fun x n _ => (hF n).equiv.refl x, fun hxy n hn => (hF n).equiv.symm (hxy n hn),
      fun hxy hyz n hn => (hF n).equiv.trans (hxy n hn) (hyz n hn)⟩
  · exact borel_all fun n => (borel_const (m ≤ n)).imp (hF n).borel
  · exact fun x => ((hF m).finite x).subset fun _ h => h m le_rfl
  · exact fun _ _ _ h n hn => h n (Nat.le_of_succ_le hn)
  · exact fun x y => ⟨capture x y, fun ⟨m, hm⟩ => inside m x y (hm m le_rfl)⟩

theorem FiniteBorel.hyperfinite {R : X → X → Prop} (h : FiniteBorel R) :
    Hyperfinite R := ⟨fun _ => R, fun _ => h, fun _ _ _ => id,
      fun _ _ => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩⟩

def On (E : X → X → Prop) (Y : Set X) (x y : X) : Prop :=
  x = y ∨ (x ∈ Y ∧ y ∈ Y ∧ E x y)

def HyperfiniteOn (E : X → X → Prop) (Y : Set X) : Prop := Hyperfinite (On E Y)

omit [MeasurableSpace X] in
theorem on_equiv {E : X → X → Prop} (hE : Equivalence E) (Y : Set X) :
    Equivalence (On E Y) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro x y (rfl|⟨hx, hy, hxy⟩)
    · exact .inl rfl
    · exact .inr ⟨hy, hx, hE.symm hxy⟩
  · rintro x y z (rfl|⟨hx, hy, hxy⟩) hyz
    · exact hyz
    rcases hyz with rfl | ⟨_, hz, hyz⟩
    · exact .inr ⟨hx, hy, hxy⟩
    · exact .inr ⟨hx, hz, hE.trans hxy hyz⟩

theorem on_borel [StandardBorelSpace X] {E : X → X → Prop} (hE : BorelRel E)
    {Y : Set X} (hY : MeasurableSet Y) : BorelRel (On E Y) := by
  have h : Borel (fun x => x ∈ Y) := hY
  exact Borel.or borel_equal ((h.comp measurable_fst).and
    ((h.comp measurable_snd).and hE))

theorem hyperfiniteOn_mono [StandardBorelSpace X] {E : X → X → Prop}
    {A B : Set X} (h : HyperfiniteOn E B) (hA : MeasurableSet A) (hab : A ⊆ B) :
    HyperfiniteOn E A := by
  obtain ⟨F, hF, hmono, htotal⟩ := h
  refine ⟨fun n => On (F n) A, fun n => ⟨on_equiv (hF n).equiv A,
    on_borel (hF n).borel hA, fun x => ((hF n).finite x).subset ?_⟩, ?_, ?_⟩
  · rintro _ (rfl|⟨_, _, h⟩)
    · exact (hF n).equiv.refl x
    · exact h
  · rintro n x y (rfl|⟨hx, hy, h⟩)
    · exact .inl rfl
    · exact .inr ⟨hx, hy, hmono n x y h⟩
  · intro x y
    constructor
    · rintro (rfl|⟨hx, hy, h⟩)
      · exact ⟨0, .inl rfl⟩
      obtain ⟨n, hn⟩ := (htotal x y).mp (.inr ⟨hab hx, hab hy, h⟩)
      exact ⟨n, .inr ⟨hx, hy, hn⟩⟩
    · rintro ⟨n, rfl|⟨hx, hy, h⟩⟩
      · exact .inl rfl
      rcases (htotal x y).mpr ⟨n, h⟩ with rfl|⟨_, _, hxy⟩
      · exact .inl rfl
      · exact .inr ⟨hx, hy, hxy⟩

variable {G : Type*} [Group G] [MulAction G X]

def BorelAction (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∀ g : G, Measurable (fun x : X => g • x)

def Orbit (G : Type*) [Group G] [MulAction G X] (x y : X) : Prop :=
  ∃ g : G, g • x = y

theorem orbit_equiv (G X : Type*) [Group G] [MulAction G X] :
    Equivalence (Orbit G : X → X → Prop) := by
  refine ⟨fun x => ⟨1, one_smul _ x⟩, ?_, ?_⟩
  · rintro x y ⟨g, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul _ _⟩
  · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h * g, mul_smul _ _ _⟩

theorem orbit_eq (G X : Type*) [Group G] [MulAction G X] :
    (Orbit G : X → X → Prop) = (MulAction.orbitRel G X).r := by
  funext x y
  rw [show (MulAction.orbitRel G X).r x y = (MulAction.orbitRel G X) x y from rfl,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact propext ⟨(orbit_equiv G X).symm, (orbit_equiv G X).symm⟩

theorem BorelAction.orbit [Countable G] [StandardBorelSpace X] (h : BorelAction G X) :
    BorelRel (Orbit G : X → X → Prop) :=
  borel_ex fun g => borel_equal.pull ((h g).comp measurable_fst) measurable_snd

theorem Hyperfinite.monotone_witness {E : X → X → Prop} (h : Hyperfinite E) :
    ∃ F : ℕ → X → X → Prop, (∀ n, FiniteBorel (F n)) ∧
      (∀ n m, n ≤ m → ∀ x y, F n x y → F m x y) ∧
      (∀ x y, E x y ↔ ∃ n, F n x y) := by
  obtain ⟨F, hF, mono, e⟩ := h
  refine ⟨F, hF, ?_, e⟩
  intro n m hnm
  induction hnm with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun x y h => mono _ x y (ih x y h)

end Weiss
end
end

/-! ## Cells -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

variable {X : Type*} [MeasurableSpace X] {E C : X → X → Prop}

/-- Partial Borel equivalence, encoding a family of disjoint finite cells. -/
structure Cells (E C : X → X → Prop) : Prop where
  symm : ∀ {x y}, C x y → C y x
  trans : ∀ {x y z}, C x y → C y z → C x z
  borel : BorelRel C
  finite : ∀ x, {y | C x y}.Finite
  inside : ∀ {x y}, C x y → E x y

/-- Equal memberships, including two empty memberships. -/
def Same (C : X → X → Prop) (x y : X) : Prop :=
  C x y ∨ (¬C x x ∧ ¬C y y)

theorem Cells.left (h : Cells E C) {x y} (hxy : C x y) : C x x :=
  h.trans hxy (h.symm hxy)

theorem Cells.right (h : Cells E C) {x y} (hxy : C x y) : C y y :=
  h.trans (h.symm hxy) hxy

theorem Cells.domain (h : Cells E C) : Borel (fun x => C x x) :=
  h.borel.pull measurable_id measurable_id

theorem Cells.same_borel (h : Cells E C) : BorelRel (Same C) :=
  Borel.or h.borel ((h.domain.not.comp measurable_fst).and (h.domain.not.comp measurable_snd))

theorem Cells.same_iff (h : Cells E C) (x y : X) :
    Same C x y ↔ ∀ z, C x z ↔ C y z := by
  constructor
  · rintro (hxy|⟨hx, hy⟩) z
    · exact ⟨h.trans (h.symm hxy), h.trans hxy⟩
    · exact ⟨fun hxz => (hx (h.left hxz)).elim, fun hyz => (hy (h.left hyz)).elim⟩
  · intro eq
    by_cases hx : C x x
    · exact .inl (h.symm ((eq x).mp hx))
    · exact .inr ⟨hx, fun hy => hx (h.left ((eq y).mpr hy))⟩

theorem Cells.same_equiv (h : Cells E C) : Equivalence (Same C) := by
  refine ⟨fun x => (h.same_iff x x).mpr fun _ => Iff.rfl, ?_, ?_⟩
  · exact fun {x y} hxy => (h.same_iff y x).mpr fun z => ((h.same_iff x y).mp hxy z).symm
  · exact fun {x y z} hxy hyz => (h.same_iff x z).mpr fun a =>
      ((h.same_iff x y).mp hxy a).trans ((h.same_iff y z).mp hyz a)

variable {J : Type*} [Countable J] [StandardBorelSpace X]

/-- Tails, not single rows, are the approximating equivalences. Infinite
coverage is sufficient; the first covering time may depend on x. -/
theorem hyperfinite_from_cells {Y : Set X} (hY : MeasurableSet Y)
    (C : ℕ → J → X → X → Prop) (hc : ∀ n j, Cells E (C n j))
    (cover : ∀ x ∈ Y, ∀ m, ∃ n ≥ m, ∃ j, C n j x x)
    (agree : ∀ x ∈ Y, ∀ y ∈ Y, E x y → ∃ m, ∀ n ≥ m, ∀ j, Same (C n j) x y) :
    HyperfiniteOn E Y := by
  let R (m : ℕ) (x y : X) := ∀ n ≥ m, ∀ j, Same (C n j) x y
  have he (m) : Equivalence (R m) :=
    ⟨fun x n _ j => (hc n j).same_equiv.refl x,
      fun hxy n hn j => (hc n j).same_equiv.symm (hxy n hn j),
      fun hxy hyz n hn j => (hc n j).same_equiv.trans (hxy n hn j) (hyz n hn j)⟩
  have hb (m) : BorelRel (R m) :=
    borel_all fun n => (borel_const (m ≤ n)).imp (borel_all fun j => (hc n j).same_borel)
  refine ⟨fun m => On (R m) Y, fun m => ⟨on_equiv (he m) Y, on_borel (hb m) hY, ?_⟩,
    ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Y
    · obtain ⟨n, hn, j, hj⟩ := cover x hx m
      refine ((hc n j).finite x).subset ?_
      rintro y (rfl|⟨_, _, h⟩)
      · exact hj
      · exact (h n hn j).resolve_right fun h' => h'.1 hj
    · refine (Set.finite_singleton x).subset ?_
      rintro y (rfl|⟨h, _, _⟩)
      · exact rfl
      · exact (hx h).elim
  · rintro m x y (rfl|⟨hx, hy, h⟩)
    · exact .inl rfl
    · exact .inr ⟨hx, hy, fun n hn => h n (Nat.le_of_succ_le hn)⟩
  · intro x y
    constructor
    · rintro (rfl|⟨hx, hy, h⟩)
      · exact ⟨0, .inl rfl⟩
      obtain ⟨m, hm⟩ := agree x hx y hy h
      exact ⟨m, .inr ⟨hx, hy, hm⟩⟩
    · rintro ⟨m, rfl|⟨hx, hy, h⟩⟩
      · exact .inl rfl
      obtain ⟨n, hn, j, hj⟩ := cover x hx m
      exact .inr ⟨hx, hy, (hc n j).inside ((h n hn j).resolve_right fun h' => h'.1 hj)⟩

theorem hyperfinite_from_columns [Finite J] {Y : Set X} (hY : MeasurableSet Y)
    (C : ℕ → J → X → X → Prop) (hc : ∀ n j, Cells E (C n j))
    (cover : ∀ x ∈ Y, ∀ m, ∃ n ≥ m, ∃ j, C n j x x)
    (division : ∀ x ∈ Y, ∀ y ∈ Y, E x y → ∃ m, ∀ j, ∀ a ≥ m, ∀ b > a,
      ¬ Same (C a j) x y → Same (C b j) x y) :
    HyperfiniteOn E Y := by
  refine hyperfinite_from_cells hY C hc cover ?_
  intro x hx y hy hxy
  obtain ⟨m, hm⟩ := division x hx y hy hxy
  have per (j : J) : ∃ k, ∀ n ≥ k, Same (C n j) x y := by
    by_cases bad : ∃ a ≥ m, ¬ Same (C a j) x y
    · obtain ⟨a, ha, hab⟩ := bad
      exact ⟨a + 1, fun b hb => hm j a ha b hb hab⟩
    · exact ⟨m, fun n hn => by_contra fun h => bad ⟨n, hn, h⟩⟩
  choose k hk using per
  obtain ⟨N, hN⟩ := (finite_range k).bddAbove
  exact ⟨N, fun n hn j => hk j n (le_trans (hN (mem_range_self j)) hn)⟩

end Weiss
end
end

/-! ## Saturation -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {E : X → X → Prop}

/-- Borel first-success selector, as a predicate rather than a partial map. -/
def First (P : ℕ → X → Prop) (i : ℕ) (x : X) : Prop :=
  P i x ∧ ∀ j < i, ¬P j x

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem first_exists {P : ℕ → X → Prop} {x : X} (h : ∃ i, P i x) : ∃ i, First P i x :=
  ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem First.unique {P : ℕ → X → Prop} {x : X} {i j : ℕ}
    (h : First P i x) (h' : First P j x) : i = j :=
  le_antisymm (le_of_not_gt fun hji => h.2 _ hji h'.1)
    (le_of_not_gt fun hij => h'.2 _ hij h.1)

omit [StandardBorelSpace X] in
theorem borel_first {P : ℕ → X → Prop} (h : ∀ i, Borel (P i)) (i : ℕ) :
    Borel (First P i) :=
  (h i).and (borel_all fun j => (borel_const (j < i)).imp (h j).not)

omit [StandardBorelSpace X] in
theorem hyperfinite_union (hE : Equivalence E) (Y : ℕ → Set X)
    (meas : ∀ i, MeasurableSet (Y i))
    (inv : ∀ i x y, E x y → x ∈ Y i → y ∈ Y i)
    (cover : ∀ x, ∃ i, x ∈ Y i)
    (each : ∀ i, HyperfiniteOn E (Y i)) :
    Hyperfinite E := by
  choose F hF mono total using fun i => Hyperfinite.monotone_witness (each i)
  let P (i : ℕ) (x : X) := x ∈ Y i
  have first (x : X) : ∃ i, First P i x := first_exists (cover x)
  have trans {i : ℕ} {x y : X} (hxy : E x y) (hx : First P i x) : First P i y :=
    ⟨inv i _ _ hxy hx.1, fun j hj hy => hx.2 j hj (inv j _ _ (hE.symm hxy) hy)⟩
  let R (n : ℕ) (x y : X) := ∃ i, First P i x ∧ First P i y ∧ F i n x y
  have hb : ∀ i, Borel (First P i) := borel_first (P := P) meas
  refine ⟨R, fun n => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨i, hi⟩ := first x
      exact ⟨i, hi, hi, (hF i n).equiv.refl x⟩
    · rintro x y ⟨i, hi, hj, h⟩
      exact ⟨i, hj, hi, (hF i n).equiv.symm h⟩
    · rintro x y z ⟨i, hx, hy, h⟩ ⟨j, hy', hz, h'⟩
      obtain rfl := hy.unique hy'
      exact ⟨i, hx, hz, (hF i n).equiv.trans h h'⟩
  · exact borel_ex fun i => ((hb i).comp measurable_fst).and
      (((hb i).comp measurable_snd).and (hF i n).borel)
  · intro x
    obtain ⟨i, hi⟩ := first x
    refine ((hF i n).finite x).subset ?_
    rintro y ⟨j, hj, _, hy⟩
    obtain rfl := hi.unique hj
    exact hy
  · rintro n x y ⟨i, hx, hy, h⟩
    exact ⟨i, hx, hy, mono i n (n+1) (Nat.le_succ _) x y h⟩
  · intro x y
    constructor
    · intro hxy
      obtain ⟨i, hi⟩ := first x
      have hj := trans hxy hi
      obtain ⟨n, hn⟩ := (total i x y).mp (.inr ⟨hi.1, hj.1, hxy⟩)
      exact ⟨n, i, hi, hj, hn⟩
    · rintro ⟨n, i, _, _, h⟩
      rcases (total i x y).mpr ⟨n, h⟩ with rfl|⟨_, _, hxy⟩
      · exact hE.refl x
      · exact hxy

variable {G : Type*} [Group G] [Countable G] [MulAction G X]

def Sat (G : Type*) [Group G] [MulAction G X] (Y : Set X) : Set X :=
  {x | ∃ g : G, g • x ∈ Y}

omit [StandardBorelSpace X] in
theorem BorelAction.sat (h : BorelAction G X) {Y : Set X} (hY : MeasurableSet Y) :
    MeasurableSet (Sat G Y) :=
  borel_ex fun g => Borel.comp (p := fun x => x ∈ Y) hY (h g)

omit [MeasurableSpace X] [StandardBorelSpace X] [Countable G] in
theorem sat_inv {Y : Set X} {x y : X} (hxy : Orbit G x y) (hx : x ∈ Sat G Y) :
    y ∈ Sat G Y := by
  obtain ⟨g, rfl⟩ := hxy
  obtain ⟨k, hk⟩ := hx
  exact ⟨k * g⁻¹, by simpa only [mul_smul, inv_smul_smul] using hk⟩

theorem hyperfinite_saturation (ha : BorelAction G X) {Y : Set X}
    (hY : MeasurableSet Y) (hf : HyperfiniteOn (Orbit G) Y) :
    HyperfiniteOn (Orbit G) (Sat G Y) := by
  obtain ⟨a, onto⟩ := exists_surjective_nat G
  let P (i : ℕ) (x : X) := a i • x ∈ Y
  have hb : ∀ i, Borel (First P i) :=
    borel_first (P := P) fun i => Borel.comp (p := fun x => x ∈ Y) hY (ha (a i))
  have first (x : X) (hx : x ∈ Sat G Y) : ∃ i, First P i x := by
    obtain ⟨g, hg⟩ := hx
    obtain ⟨i, rfl⟩ := onto g
    exact first_exists ⟨i, hg⟩
  obtain ⟨F, hF, mono, total⟩ := Hyperfinite.monotone_witness hf
  let R (n : ℕ) (x y : X) := x = y ∨
    ∃ i ≤ n, ∃ j ≤ n, First P i x ∧ First P j y ∧ F n (a i • x) (a j • y)
  refine ⟨R, fun n => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro x y (rfl|⟨i, hi, j, hj, hx, hy, h⟩)
      · exact .inl rfl
      · exact .inr ⟨j, hj, i, hi, hy, hx, (hF n).equiv.symm h⟩
    · rintro x y z (rfl|⟨i, hi, j, hj, hx, hy, h⟩) h'
      · exact h'
      rcases h' with rfl|⟨k, _, l, hl, hy', hz, h'⟩
      · exact .inr ⟨i, hi, j, hj, hx, hy, h⟩
      obtain rfl := hy.unique hy'
      exact .inr ⟨i, hi, l, hl, hx, hz, (hF n).equiv.trans h h'⟩
  · exact Borel.or borel_equal (borel_ex fun i => (borel_const (i ≤ n)).and
      (borel_ex fun j => (borel_const (j ≤ n)).and (((hb i).comp measurable_fst).and
      (((hb j).comp measurable_snd).and ((hF n).borel.pull ((ha (a i)).comp measurable_fst)
        ((ha (a j)).comp measurable_snd))))))
  · intro x
    let B (i j : ℕ) := (fun w : X => (a j)⁻¹ • w) '' {w : X | F n (a i • x) w}
    have hB : (⋃ i ∈ Iic n, ⋃ j ∈ Iic n, B i j).Finite :=
      (finite_Iic n).biUnion fun i _ => (finite_Iic n).biUnion fun j _ =>
        ((hF n).finite _).image _
    refine (hB.insert x).subset ?_
    rintro y (rfl|⟨i, hi, j, hj, hx, hy, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi,
        mem_iUnion₂.mpr ⟨j, hj, a j • y, h, inv_smul_smul _ _⟩⟩)
  · rintro n x y (rfl|⟨i, hi, j, hj, hx, hy, h⟩)
    · exact .inl rfl
    · exact .inr ⟨i, Nat.le_succ_of_le hi, j, Nat.le_succ_of_le hj, hx, hy,
        mono n (n+1) (Nat.le_succ _) _ _ h⟩
  · intro x y
    have E := orbit_equiv G X
    have step (i : ℕ) (z : X) : Orbit G z (a i • z) := ⟨a i, rfl⟩
    constructor
    · rintro (rfl|⟨hx, hy, hxy⟩)
      · exact ⟨0, .inl rfl⟩
      obtain ⟨i, hi⟩ := first x hx
      obtain ⟨j, hj⟩ := first y hy
      have h' := E.trans (E.symm (step i x)) (E.trans hxy (step j y))
      obtain ⟨n, hn⟩ := (total _ _).mp (.inr ⟨hi.1, hj.1, h'⟩)
      exact ⟨n+i+j, .inr ⟨i, by omega, j, by omega, hi, hj, mono n _ (by omega) _ _ hn⟩⟩
    · rintro ⟨n, rfl|⟨i, _, j, _, hx, hy, h⟩⟩
      · exact .inl rfl
      have h' : Orbit G (a i • x) (a j • y) := by
        rcases (total _ _).mpr ⟨n, h⟩ with eq | h'
        · rw [eq]
          exact E.refl _
        · exact h'.2.2
      exact .inr ⟨⟨a i, hx.1⟩, ⟨a j, hy.1⟩,
        E.trans (step i x) (E.trans h' (E.symm (step j y)))⟩

/-- Remove countably many possibly non-invariant hyperfinite exceptions.
They are saturated first; the remaining domain is invariant. -/
theorem hyperfinite_except (ha : BorelAction G X) (Y : ℕ → Set X)
    (meas : ∀ i, MeasurableSet (Y i))
    (each : ∀ i, HyperfiniteOn (Orbit G) (Y i))
    (good : HyperfiniteOn (Orbit G) (⋃ i, Sat G (Y i))ᶜ) :
    Hyperfinite (Orbit G : X → X → Prop) := by
  let U := ⋃ i, Sat G (Y i)
  let Z : ℕ → Set X := fun i => Nat.casesOn i Uᶜ (fun j => Sat G (Y j))
  refine hyperfinite_union (orbit_equiv _ _) Z ?_ ?_ ?_ ?_
  · rintro (_|i)
    · exact (MeasurableSet.iUnion fun j => ha.sat (meas j)).compl
    · exact ha.sat (meas i)
  · rintro (_|i) x y hxy hx
    · change y ∉ U
      intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact hx (mem_iUnion.mpr ⟨i, sat_inv ((orbit_equiv _ _).symm hxy) hi⟩)
    · exact sat_inv hxy hx
  · intro x
    by_cases h : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i+1, hi⟩
    · exact ⟨0, h⟩
  · rintro (_|i)
    · exact good
    · exact hyperfinite_saturation ha (meas i) (each i)

end Weiss
end
end

/-! ## Graph -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

structure Test (S : Set G) : Prop where
  fin : S.Finite
  one : (1 : G) ∈ S
  inv : ∀ {g}, g ∈ S → g⁻¹ ∈ S

theorem Test.pow (h : Test S) (n : ℕ) : Test (S ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨finite_singleton _, mem_one.mpr rfl,
      fun hg => mem_one.mpr (by rw [mem_one.mp hg, inv_one])⟩
  | succ n ih =>
    refine ⟨by rw [pow_succ]; exact ih.fin.mul h.fin, one_mem_pow h.one, ?_⟩
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
    rw [pow_succ', mul_inv_rev]
    exact mul_mem_mul (h.inv hb) (ih.inv ha)

theorem Test.sandwich (h : Test S) (k : Test T) : Test (S * T * S) := by
  refine ⟨(h.fin.mul k.fin).mul h.fin, ?_, ?_⟩
  · simpa only [one_mul] using mul_mem_mul (mul_mem_mul h.one k.one) h.one
  · intro g hg
    obtain ⟨ab, hab, c, hc, rfl⟩ := mem_mul.mp hg
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hab
    rw [mul_inv_rev, mul_inv_rev, ← mul_assoc]
    exact mul_mem_mul (mul_mem_mul (h.inv hc) (k.inv hb)) (h.inv ha)

theorem Test.inc (h : Test S) {n : ℕ} (hn : 1 ≤ n) : S ⊆ S ^ n := by
  simpa only [pow_one] using pow_subset_pow_right h.one hn

def Step (S : Set G) (x y : X) : Prop := ∃ g ∈ S, g • x = y

theorem Step.orbit (h : Step S x y) : Orbit G x y :=
  let ⟨g, _, hg⟩ := h; ⟨g, hg⟩

theorem Step.mono (h : Step S x y) (k : S ⊆ T) : Step T x y :=
  let ⟨g, hg, eq⟩ := h; ⟨g, k hg, eq⟩

theorem Step.comp (k : Step T y z) (h : Step S x y) : Step (T * S) x z := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := k
  exact ⟨t * g, mul_mem_mul ht hg, mul_smul _ _ _⟩

theorem Step.flip (h : Step S x y) : Step (S⁻¹) y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, mem_inv.mpr (by rwa [inv_inv]), inv_smul_smul _ _⟩

theorem Step.symm (h : Step S x y) (t : Test S) : Step S y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, t.inv hg, inv_smul_smul _ _⟩

theorem Test.refl (t : Test S) (x : X) : Step S x x := ⟨1, t.one, one_smul _ _⟩

theorem step_mul : Step (T * S) x z ↔ ∃ y, Step S x y ∧ Step T y z := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨t, ht, s, hs, rfl⟩ := mem_mul.mp hg
    exact ⟨s • x, ⟨s, hs, rfl⟩, ⟨t, ht, (mul_smul _ _ _).symm⟩⟩
  · rintro ⟨y, h, k⟩
    exact k.comp h

def tube (S : Set G) (Y : Set X) : Set X := {y | ∃ x ∈ Y, Step S x y}

theorem Test.sub_tube (t : Test S) (A : Set X) : A ⊆ tube S A :=
  fun x hx => ⟨x, hx, t.refl x⟩

theorem tube_mono (s : S ⊆ T) (a : A ⊆ B) : tube S A ⊆ tube T B := by
  rintro _ ⟨x, hx, h⟩
  exact ⟨x, a hx, h.mono s⟩

theorem tube_mul (S T : Set G) (Y : Set X) : tube (T * S) Y = tube T (tube S Y) := by
  ext z
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, a, b⟩ := step_mul.mp h
    exact ⟨y, ⟨x, hx, a⟩, b⟩
  · rintro ⟨y, ⟨x, hx, a⟩, b⟩
    exact ⟨x, hx, b.comp a⟩

theorem tube_union (S : Set G) (A B : Set X) :
    tube S (A ∪ B) = tube S A ∪ tube S B := by
  ext x
  constructor
  · rintro ⟨y, hy|hy, h⟩
    · exact .inl ⟨y, hy, h⟩
    · exact .inr ⟨y, hy, h⟩
  · rintro (⟨y, hy, h⟩|⟨y, hy, h⟩)
    · exact ⟨y, .inl hy, h⟩
    · exact ⟨y, .inr hy, h⟩

theorem BorelAction.tube [Countable G] [MeasurableSpace X] (ha : BorelAction G X)
    (S : Set G) (h : MeasurableSet A) : MeasurableSet (tube S A) := by
  have b (g : G) : Borel (fun y : X => g ∈ S ∧ g⁻¹ • y ∈ A) :=
    (borel_const (g ∈ S)).and (Borel.comp (p := fun x => x ∈ A) h (ha g⁻¹))
  refine (borel_ex b).congr (q := fun x => x ∈ Weiss.tube S A) ?_
  intro y
  constructor
  · rintro ⟨g, hg, hy⟩
    exact ⟨g⁻¹ • y, hy, g, hg, smul_inv_smul _ _⟩
  · rintro ⟨x, hx, g, hg, rfl⟩
    exact ⟨g, hg, by simpa only [inv_smul_smul]⟩

def AtMost (A : Set X) (n : ℕ) : Prop := A.Finite ∧ A.ncard ≤ n

theorem AtMost.sub (h : AtMost A D) (k : B ⊆ A) : AtMost B D :=
  ⟨h.1.subset k, le_trans (ncard_le_ncard k h.1) h.2⟩

theorem AtMost.weaken (h : AtMost A D) (k : D ≤ M) : AtMost A M :=
  ⟨h.1, le_trans h.2 k⟩

theorem AtMost.tube (h : AtMost A D) (hs : S.Finite) :
    AtMost (tube S A) (S.ncard * D) := by
  let f (w : G × X) := w.1 • w.2
  have hfin := hs.prod h.1
  have hu : AtMost (f '' (S ×ˢ A)) (S.ncard * D) :=
    ⟨hfin.image f, (ncard_image_le hfin).trans
      (by rw [ncard_prod]; exact Nat.mul_le_mul_left _ h.2)⟩
  apply hu.sub
  rintro y ⟨x, hx, g, hg, rfl⟩
  exact ⟨(g,x), ⟨hg,hx⟩, rfl⟩

theorem ncard_mul_le (hs : S.Finite) (ht : T.Finite) :
    (S * T).ncard ≤ S.ncard * T.ncard := by
  let f (w : G × G) := w.1 * w.2
  have he : S * T = f '' (S ×ˢ T) := by
    ext g
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp h
      exact ⟨(a,b), ⟨ha,hb⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
      exact mul_mem_mul ha hb
  rw [he]
  exact (ncard_image_le (hs.prod ht)).trans (le_of_eq ncard_prod)

/-- Induced reachability, with both endpoints in the domain, also for length zero. -/
inductive Reach (S : Set G) (Y : Set X) (x : X) : X → Prop
  | refl (hx : x ∈ Y) : Reach S Y x x
  | tail {y z : X} (h : Reach S Y x y) (e : Step S y z) (hz : z ∈ Y) : Reach S Y x z

theorem Reach.left (h : Reach S Y x y) : x ∈ Y := by
  induction h with
  | refl hx => exact hx
  | tail _ _ _ ih => exact ih

theorem Reach.right (h : Reach S Y x y) : y ∈ Y := by
  cases h with
  | refl hx => exact hx
  | tail _ _ hz => exact hz

theorem Reach.mono (h : Reach S A x y) (hs : S ⊆ T) (ha : A ⊆ B) : Reach T B x y := by
  induction h with
  | refl hx => exact .refl (ha hx)
  | tail _ e hz ih => exact ih.tail (e.mono hs) (ha hz)

theorem Reach.trans (h : Reach S Y x y) (k : Reach S Y y z) : Reach S Y x z := by
  induction k with
  | refl => exact h
  | tail _ e hz ih => exact ih.tail e hz

theorem Reach.symm (h : Reach S Y x y) (hs : Test S) : Reach S Y y x := by
  induction h with
  | refl hx => exact .refl hx
  | tail h e hz ih => exact ((Reach.refl hz).tail (e.symm hs) h.right).trans ih

theorem Reach.orbit (h : Reach S Y x y) : Orbit G x y := by
  induction h with
  | refl => exact (orbit_equiv _ _).refl _
  | tail _ e _ ih => exact (orbit_equiv _ _).trans ih e.orbit

theorem Reach.propagate (h : Reach S Y x y) {P : X → Prop} (hx : P x)
    (f : ∀ a b, Reach S Y x a → P a → Step S a b → b ∈ Y → P b) : P y := by
  induction h with
  | refl => exact hx
  | tail p e hb ih => exact f _ _ p ih e hb

def Comp (S : Set G) (Y : Set X) (x : X) : Set X := {y | Reach S Y x y}

def Small (S : Set G) (Y : Set X) (D : ℕ) : Prop := ∀ x, AtMost (Comp S Y x) D

theorem Small.sub (h : Small S A D) (hs : T ⊆ S) (ha : B ⊆ A) : Small T B D :=
  fun x => (h x).sub fun _ h' => Reach.mono h' hs ha

theorem Small.weaken (h : Small S A D) (hd : D ≤ M) : Small S A M :=
  fun x => (h x).weaken hd

theorem small_empty (S : Set G) (D : ℕ) : Small S (∅ : Set X) D := by
  intro x
  have hempty : Comp S (∅ : Set X) x = ∅ :=
    eq_empty_of_forall_notMem fun _ h => Reach.left h
  rw [hempty]
  exact ⟨finite_empty, by simp⟩

theorem reach_in (R : Set X) (x : X)
    (h : ∀ y, Reach S Y x y → y ∈ R) :
    Comp S Y x ⊆ Comp S R x := by
  intro y hxy
  change Reach S Y x y at hxy
  induction hxy with
  | refl hx => exact Reach.refl (h _ (.refl hx))
  | tail p e hz ih => exact Reach.tail ih e (h _ (p.tail e hz))

/-- Cardinality implies a uniform test witness, via strictly growing balls. -/
theorem Reach.shorten (h : Reach S Y x y) (hs : Test S)
    (bound : AtMost (Comp S Y x) D) : Step (S ^ D) x y := by
  let B (n : ℕ) := {z | Reach S Y x z ∧ Step (S ^ n) x z}
  have sub (n) : B n ⊆ Comp S Y x := fun _ h => h.1
  have fin (n) := bound.1.subset (sub n)
  have mono {a b : ℕ} (hab : a ≤ b) : B a ⊆ B b :=
    fun _ h => ⟨h.1, h.2.mono (pow_subset_pow_right hs.one hab)⟩
  by_contra hy
  have lt (n : ℕ) (hn : n < D) : B n ⊂ B (n+1) := by
    refine ⟨mono (Nat.le_succ _), ?_⟩
    intro bad
    apply hy
    refine (h.propagate (P := fun z => z ∈ B n)
      ⟨.refl h.left, (hs.pow n).refl x⟩ ?_).2.mono
      (pow_subset_pow_right hs.one hn.le)
    intro a b p ha e hb
    apply bad
    exact ⟨p.tail e hb, by rw [pow_succ']; exact e.comp ha.2⟩
  have lower (n : ℕ) (hn : n ≤ D) : n < (B n).ncard := by
    induction n with
    | zero =>
      exact (ncard_pos (fin _)).mpr ⟨x, .refl h.left, (hs.pow 0).refl x⟩
    | succ n ih =>
      exact lt_of_le_of_lt (ih (by omega)) (ncard_lt_ncard (lt n hn) (fin _))
  exact (not_lt_of_ge ((bound.sub (sub D)).2)) (lower D le_rfl)

theorem Small.step (h : Small S A D) (hs : Test S) (hx : Reach S A x y) :
    Step (S ^ D) x y := hx.shorten hs (h x)

end Weiss
end
end

/-! ## Shortcut -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

theorem small_of_points
    (h : ∀ x ∈ A, AtMost (Comp S A x) D) : Small S A D := by
  intro x
  by_cases hx : x ∈ A
  · exact h x hx
  · exact (small_empty S D x).sub fun _ hy => (hx (Reach.left hy)).elim

theorem Small.separated_union (ha : Small S A D) (hb : Small S B M)
    (hs : Test S) (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ Step S x y) :
    Small S (A ∪ B) (max D M) := by
  apply small_of_points
  rintro x (hx|hx)
  · refine ((ha x).weaken (le_max_left D M)).sub (reach_in A x ?_)
    intro y p
    refine p.propagate hx ?_
    rintro a b _ h e (hb'|hb')
    · exact hb'
    · exact (sep _ h _ hb' e).elim
  · refine ((hb x).weaken (le_max_right D M)).sub (reach_in B x ?_)
    intro y p
    refine p.propagate hx ?_
    rintro a b _ h e (ha'|ha')
    · exact (sep _ ha' _ h (e.symm hs)).elim
    · exact ha'

theorem Small.lift (ha : Small S A D) (hu : U.Finite)
    (lift : ∀ a b x y : X, Step U a x → Step U b y → Step T x y → Step S a b)
    (sub : B ⊆ tube U A) : Small T B (U.ncard * D) := by
  apply small_of_points
  intro x hx
  obtain ⟨a, ha', hax⟩ := sub hx
  refine ((ha a).tube hu).sub ?_
  intro y p
  change Reach T B x y at p
  induction p with
  | refl => exact ⟨a, Reach.refl ha', hax⟩
  | @tail y z p e hz ih =>
    obtain ⟨b, hb, hby⟩ := ih
    obtain ⟨c, hc, hcz⟩ := sub hz
    exact ⟨c, Reach.tail hb (lift _ _ _ _ hby hcz e) hc, hcz⟩

theorem Small.lift_sub (ha : Small S A D) (hu : U.Finite)
    (inc : U⁻¹ * T * U ⊆ S) (sub : B ⊆ tube U A) :
    Small T B (U.ncard * D) := by
  refine ha.lift hu ?_ sub
  intro a b x y ha' hb' e
  exact ((hb'.flip.comp e).comp ha').mono inc

/-- Shortcut through one old component of cardinality at most D. -/
theorem Small.bridge (ha : Small S A D) (hs : Test S)
    {a b : X} (start : Step S x a) (p : Reach S A a b) (last : Step S b y) :
    Step (S ^ (D + 2)) x y := by
  rw [pow_succ, pow_succ' S D]
  exact (last.comp (ha.step hs p)).comp start

theorem Small.shortcut_from (ha : Small S A D) (hs : Test S) (hx : x ∈ B)
    (p : Reach S (A ∪ B) x y) :
    ∃ z, Reach (S ^ (D + 2)) B x z ∧
      (y = z ∨ ∃ a, Step S z a ∧ Reach S A a y) := by
  induction p with
  | refl => exact ⟨x, .refl hx, .inl rfl⟩
  | @tail u v p e hv ih =>
    obtain ⟨z, hz, st⟩ := ih
    by_cases h : v ∈ B
    · refine ⟨v, hz.tail ?_ h, .inl rfl⟩
      rcases st with rfl|⟨a, ha', p'⟩
      · exact e.mono (hs.inc (by omega))
      · exact ha.bridge hs ha' p' e
    · have hv' : v ∈ A := hv.resolve_right h
      refine ⟨z, hz, .inr ?_⟩
      rcases st with rfl|⟨a, ha', p'⟩
      · exact ⟨v, e, .refl hv'⟩
      · exact ⟨a, ha', p'.tail e hv'⟩

theorem Small.shortcut (ha : Small S A D) (hs : Test S)
    (hb : Small (S ^ (D + 2)) B M) :
    Small S (A ∪ B) (max D ((S ^ (D + 2)).ncard * M)) := by
  intro x
  by_cases hit : ∃ z ∈ B, Reach S (A ∪ B) x z
  · obtain ⟨z, hz, hz'⟩ := hit
    refine (((hb z).tube (hs.pow _).fin).weaken (le_max_right D _)).sub ?_
    intro y p
    obtain ⟨w, hw, st⟩ := ha.shortcut_from hs hz ((hz'.symm hs).trans p)
    refine ⟨w, hw, ?_⟩
    rcases st with rfl|⟨a, e, p'⟩
    · exact (hs.pow _).refl _
    · exact ha.bridge hs e p' (hs.refl _)
  · refine ((ha x).weaken (le_max_left D _)).sub (reach_in A x ?_)
    intro y p
    exact p.right.resolve_right fun h => hit ⟨y, h, p⟩

end Weiss
end
end
