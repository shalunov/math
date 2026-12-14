module

public import BorelProof.TwoScale
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Group
public import Mathlib.Order.Interval.Set.Nat

/-!
# Borel nets, packing and polynomial growth in nilpotent groups
-/

/-! ## MIS -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable [MeasurableSpace X]

theorem isolate_finite [StandardBorelSpace X] :
    ∃ U : ℕ → Set X, (∀ i, MeasurableSet (U i)) ∧
    ∀ x (A : Set X), A.Finite → x ∉ A → ∃ i, x ∈ U i ∧ ∀ y ∈ A, y ∉ U i := by
  obtain ⟨B,hB,sep⟩ := exists_seq_separating X MeasurableSet.empty univ
  let V (p : Finset ℕ × Finset ℕ) : Set X :=
    {x | (∀ i ∈ p.1, x ∈ B i) ∧ (∀ i ∈ p.2, x ∉ B i)}
  have mv (p) : MeasurableSet (V p) := by
    have b (i) : Borel (fun x => x ∈ B i) := hB i
    exact (borel_all fun i => (borel_const (i ∈ p.1)).imp (b i)).and
      (borel_all fun i => (borel_const (i ∈ p.2)).imp (b i).not)
  obtain ⟨a,onto⟩ := exists_surjective_nat (Finset ℕ × Finset ℕ)
  refine ⟨fun i => V (a i), fun i => mv _, ?_⟩
  intro x A hA h
  suffices ∃ p, x ∈ V p ∧ ∀ y ∈ A, y ∉ V p by
    obtain ⟨p, hp⟩ := this
    obtain ⟨i,rfl⟩ := onto p
    exact ⟨i,hp⟩
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨(∅,∅), by simp [V]⟩
  | @insert y A _ _ ih =>
    obtain ⟨⟨f,g⟩,hx,avoid⟩ := ih (fun hx => h (Or.inr hx))
    obtain ⟨i,hi⟩ : ∃ i, ¬(x ∈ B i ↔ y ∈ B i) := by
      by_contra! same
      exact h (.inl (sep x (mem_univ _) y (mem_univ _) same))
    by_cases hx' : x ∈ B i
    · refine ⟨(insert i f,g),⟨?_,hx.2⟩,?_⟩
      · exact fun j hj => (Finset.mem_insert.mp hj).elim
          (fun eq => eq.symm ▸ hx') (hx.1 j)
      · rintro z (rfl|hz) h'
        · exact hi (iff_of_true hx' (h'.1 i (Finset.mem_insert_self _ _)))
        · exact avoid z hz ⟨fun j hj => h'.1 _ (Finset.mem_insert_of_mem hj),h'.2⟩
    · refine ⟨(f,insert i g),⟨hx.1,?_⟩,?_⟩
      · exact fun j hj => (Finset.mem_insert.mp hj).elim
          (fun eq => eq.symm ▸ hx') (hx.2 j)
      · rintro z (rfl|hz) h'
        · exact hi (iff_of_false hx' (h'.2 i (Finset.mem_insert_self _ _)))
        · exact avoid z hz ⟨h'.1,fun j hj => h'.2 _ (Finset.mem_insert_of_mem hj)⟩

variable {E : X → X → Prop}

structure LocalGraph (E : X → X → Prop) : Prop where
  symm : ∀ {x y}, E x y → E y x
  noLoop : ∀ x, ¬E x x
  finite : ∀ x, {y | E x y}.Finite
  neighbors : ∀ A : Set X, MeasurableSet A → Borel (fun x => ∃ y ∈ A, E x y)

def Indep (E : X → X → Prop) (A : Set X) := ∀ x ∈ A, ∀ y ∈ A, ¬E x y

theorem LocalGraph.of_orbit [Countable G] (ha : BorelAction G X)
    (he : BorelRel E) (symm : ∀ {x y}, E x y → E y x)
    (irr : ∀ x, ¬E x x) (fin : ∀ x, {y | E x y}.Finite)
    (orb : ∀ {x y}, E x y → Orbit G x y) :
    LocalGraph E := by
  refine ⟨symm, irr, fin, ?_⟩
  intro A hA
  have b : Borel (fun x => x ∈ A) := hA
  exact ha.ex_orbit (p := fun x y => y ∈ A ∧ E x y) measurable_id
    ((b.comp measurable_snd).and he) fun _ _ h => orb h.2

theorem LocalGraph.pieces [StandardBorelSpace X] (he : LocalGraph E) :
    ∃ U : ℕ → Set X, (∀ i, MeasurableSet (U i)) ∧
    (∀ i, Indep E (U i)) ∧ ∀ x, ∃ i, x ∈ U i := by
  obtain ⟨B,hB,iso⟩ := isolate_finite (X := X)
  let U (i) := {x | x ∈ B i ∧ ¬∃ y ∈ B i, E x y}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact fun i => (hB i).inter (he.neighbors _ (hB i)).not
  · exact fun i _ hx y hy e => hx.2 ⟨y,hy.1,e⟩
  · intro x
    obtain ⟨i,hi,avoid⟩ := iso x _ (he.finite x) (he.noLoop x)
    exact ⟨i,hi,fun ⟨y,hy,e⟩ => avoid y e hy⟩

theorem LocalGraph.mis [StandardBorelSpace X] (he : LocalGraph E) (hA : MeasurableSet A) :
    ∃ B ⊆ A, MeasurableSet B ∧ Indep E B ∧ ∀ x ∈ A, x ∈ B ∨ ∃ y ∈ B, E x y := by
  obtain ⟨U,hU,ind,cover⟩ := he.pieces
  let step (i : ℕ) (B : Set X) := B ∪ {x | x ∈ A ∧ x ∈ U i ∧ ¬∃ y ∈ B, E x y}
  let B : ℕ → Set X := Nat.rec (motive := fun _ => Set X) ∅ step
  have mono : Monotone B := monotone_nat_of_le_succ fun _ => subset_union_left
  have prop (n) : B n ⊆ A ∧ MeasurableSet (B n) ∧ Indep E (B n) := by
    induction n with
    | zero => exact ⟨empty_subset _, MeasurableSet.empty, fun _ hx => False.elim hx⟩
    | succ n ih =>
      obtain ⟨sub,meas,good⟩ := ih
      change step n (B n) ⊆ A ∧ MeasurableSet (step n (B n)) ∧ Indep E (step n (B n))
      refine ⟨?_,meas.union (hA.inter ((hU n).inter (he.neighbors _ meas).not)),?_⟩
      · rintro x (hx|hx)
        · exact sub hx
        · exact hx.1
      · rintro x (hx|hx) y (hy|hy) e
        · exact good x hx y hy e
        · exact hy.2.2 ⟨x,hx,he.symm e⟩
        · exact hx.2.2 ⟨y,hy,e⟩
        · exact ind n x hx.2.1 y hy.2.1 e
  refine ⟨⋃ n, B n, iUnion_subset (fun n => (prop n).1),
    MeasurableSet.iUnion fun n => (prop n).2.1, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    exact (prop (max n m)).2.2 x (mono (le_max_left _ _) hn) y
      (mono (le_max_right _ _) hm)
  · intro x hx
    obtain ⟨n,hn⟩ := cover x
    rcases Classical.em (∃ y : X, y ∈ B n ∧ E x y) with hit|hit
    · obtain ⟨y,hy,e⟩ := hit
      exact .inr ⟨y, mem_iUnion.mpr ⟨n,hy⟩, e⟩
    · exact .inl (mem_iUnion.mpr ⟨n+1, .inr ⟨hx,hn,hit⟩⟩)

/-- Borel colorings are recorded by measurable fibers, without a choice
of measurable-space instance on the palette. -/
def Colorable (E : X → X → Prop) (A : Set X) (d : ℕ) :=
  ∃ c : X → Fin d, (∀ i, Borel (fun x => c x = i)) ∧
    ∀ x ∈ A, ∀ y ∈ A, E x y → c x ≠ c y

theorem LocalGraph.color [StandardBorelSpace X] (he : LocalGraph E)
    (hA : MeasurableSet A) (bound : ∀ x ∈ A, {y | y ∈ A ∧ E x y}.ncard ≤ D) :
    Colorable E A (D+1) := by
  induction D generalizing A with
  | zero =>
    refine ⟨fun _ => 0, fun i => borel_const _, ?_⟩
    intro x hx y hy e
    have fin := (he.finite x).subset (show {z | z ∈ A ∧ E x z} ⊆ _ from fun _ h => h.2)
    exact False.elim ((not_lt_of_ge (bound _ hx)) ((ncard_pos fin).mpr ⟨y,hy,e⟩))
  | succ d ih =>
    obtain ⟨B,sub,meas,ind,maximal⟩ := he.mis hA
    have smaller : ∀ x ∈ A \ B, {y | y ∈ A \ B ∧ E x y}.ncard ≤ d := by
      intro x hx
      obtain ⟨y,hy,e⟩ := (maximal x hx.1).resolve_left hx.2
      have fin := (he.finite x).subset (show {z | z ∈ A ∧ E x z} ⊆ _ from fun _ h => h.2)
      have lt : {z | z ∈ A \ B ∧ E x z} ⊂ {z | z ∈ A ∧ E x z} :=
        ⟨fun _ h => ⟨h.1.1,h.2⟩,fun inc => (inc (show y ∈ _ from ⟨sub hy,e⟩)).1.2 hy⟩
      exact Nat.le_of_lt_succ ((ncard_lt_ncard lt fin).trans_le (bound x hx.1))
    obtain ⟨c,hc,good⟩ := ih (hA.diff meas) smaller
    let f (x : X) : Fin (d+2) := if x ∈ B then 0 else (c x).succ
    refine ⟨f, ?_, ?_⟩
    · intro i
      have b : Borel (fun x => x ∈ B) := meas
      refine Fin.cases ?_ (fun j => ?_) i
      · exact b.congr fun x => by simp [f]
      · exact (b.not.and (hc j)).congr fun x => by
          by_cases hx : x ∈ B <;> simp [f,hx,Ne.symm (Fin.succ_ne_zero j)]
    · intro x hx y hy e
      by_cases a : x ∈ B
      · have b : y ∉ B := fun b => ind x a y b e
        simp [f,a,b,Ne.symm (Fin.succ_ne_zero (c y))]
      · by_cases b : y ∈ B
        · simp [f,a,b]
        · simpa [f,a,b] using good x ⟨hx,a⟩ y ⟨hy,b⟩ e

end Weiss
end
end

/-! ## Net -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

def Adj (S : Set G) (x y : X) : Prop := Step S x y ∧ x ≠ y

theorem Indep.eq {Z : Set X} (h : Indep (Adj S) Z) (hx : x ∈ Z) (hy : y ∈ Z)
    (e : Step S x y) : x = y := by_contra fun hn => h x hx y hy ⟨e,hn⟩

/-- Packing is done in the group, not an assumed free orbit. -/
theorem Indep.packing {Z : Set X} (h : Indep (Adj S) Z)
    (sub : Y ⊆ Z) (A C : Set G) (hA : Test A) (hC : Test C)
    (sep : A * A ⊆ S) (x : X) (near : ∀ y ∈ Y, Step C x y) :
    A.ncard * Y.ncard ≤ (A * C).ncard := by
  choose! g hg hxy using near
  let f (w : G × X) := w.1 * g w.2
  rw [← ncard_prod]
  refine ncard_le_ncard_of_injOn f ?_ ?_ (hA.fin.mul hC.fin)
  · rintro ⟨a,y⟩ ⟨ha,hy⟩
    exact mul_mem_mul ha (hg y hy)
  · rintro ⟨a,y⟩ ⟨ha,hy⟩ ⟨b,z⟩ ⟨hb,hz⟩ eq
    change a * g y = b * g z at eq
    have e : a • y = b • z := by
      conv_lhs => rhs; rw [← hxy y hy]
      conv_rhs => rhs; rw [← hxy z hz]
      rw [← mul_smul, ← mul_smul, eq]
    have s : Step S y z :=
      ⟨b⁻¹*a,sep (mul_mem_mul (hA.inv hb) ha),by rw [mul_smul,e,inv_smul_smul]⟩
    obtain rfl := h.eq (sub hy) (sub hz) s
    obtain rfl := mul_right_cancel eq
    rfl

theorem Indep.count {Z : Set X} (h : Indep (Adj S) Z)
    (sub : Y ⊆ Z) (A C : Set G) (hA : Test A) (hC : Test C)
    (sep : A * A ⊆ S) (x : X) (near : ∀ y ∈ Y, Step C x y)
    (packing : (A * C).ncard ≤ A.ncard * D) : Y.ncard ≤ D :=
  le_of_mul_le_mul_left ((h.packing sub A C hA hC sep x near).trans packing)
    ((ncard_pos hA.fin).mpr ⟨1,hA.one⟩)

variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]

theorem BorelAction.adj (ha : BorelAction G X) (hs : Test S) :
    LocalGraph (Adj S : X → X → Prop) :=
  LocalGraph.of_orbit ha (Borel.and (ha.step S) (Borel.not borel_equal))
    (fun h => ⟨h.1.symm hs, Ne.symm h.2⟩)
    (fun _ h => h.2 rfl)
    (Visible.fin (fun h => h.1) hs.fin) (fun h => h.1.orbit)

theorem BorelAction.net (ha : BorelAction G X) (hs : Test S) :
    ∃ Z : Set X, MeasurableSet Z ∧ Indep (Adj S) Z ∧ ∀ x, ∃ z ∈ Z, Step S x z := by
  obtain ⟨Z,_,hZ,ind,cov⟩ := (ha.adj hs).mis MeasurableSet.univ
  refine ⟨Z,hZ,ind,fun x => ?_⟩
  rcases cov x (mem_univ _) with hx|⟨z,hz,e⟩
  · exact ⟨x,hx,hs.refl x⟩
  · exact ⟨z,hz,e.1⟩

omit [StandardBorelSpace X] in
theorem BorelAction.select (ha : BorelAction G X)
    {p : X → G → Prop} (hp : ∀ g, Borel (fun x => p x g))
    (ex : ∀ x, ∃ g, p x g) :
    ∃ f : X → X, Measurable f ∧ ∀ x, ∃ g, p x g ∧ f x = g • x := by
  obtain ⟨b,onto⟩ := exists_surjective_nat G
  let P (i : ℕ) (x : X) := p x (b i)
  have found (x : X) : ∃ i, First P i x := by
    obtain ⟨g,hg⟩ := ex x
    obtain ⟨i,rfl⟩ := onto g
    exact first_exists ⟨i,hg⟩
  choose index first using found
  refine ⟨fun x => b (index x) • x, ?_, fun x => ⟨_,(first x).1,rfl⟩⟩
  intro A hA
  have h : Borel (fun x => x ∈ A) := hA
  have hb : ∀ i, Borel (First P i) := borel_first fun i => hp (b i)
  refine (borel_ex fun i => (hb i).and (h.comp (ha (b i)))).congr
    (q := fun x => b (index x) • x ∈ A) ?_
  intro x
  constructor
  · rintro ⟨i,hi,hx⟩
    rwa [(first x).unique hi]
  · exact fun hx => ⟨_,first x,hx⟩

structure Net (S : Set G) (f : X → X) : Prop where
  measurable : Measurable f
  close : ∀ x, Step S x (f x)
  unique : ∀ x y, Step S (f x) (f y) → f x = f y

theorem BorelAction.net_map (ha : BorelAction G X) (hs : Test S) :
    ∃ f : X → X, Net S f := by
  obtain ⟨Z,hZ,ind,cov⟩ := ha.net hs
  have bz : Borel (fun x => x ∈ Z) := hZ
  obtain ⟨f,hf,good⟩ := ha.select (p := fun x g => g ∈ S ∧ g • x ∈ Z)
    (fun g => (borel_const (g ∈ S)).and (bz.comp (ha g))) (by
      intro x
      obtain ⟨z,hz,g,hg,rfl⟩ := cov x
      exact ⟨g,hg,hz⟩)
  have cent (x) : f x ∈ Z := by
    obtain ⟨g,hg,hx⟩ := good x
    rw [hx]
    exact hg.2
  refine ⟨f,hf,?_,fun x y => ind.eq (cent x) (cent y)⟩
  intro x
  obtain ⟨g,hg,hx⟩ := good x
  exact ⟨g,hg.1,hx.symm⟩

end Weiss
end
end

/-! ## Packing -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

/-- A finite-scale packing certificate relative to an arbitrary subgroup. -/
def Packing (K : Subgroup G) (D : ℕ) : Prop :=
  ∀ T : Set G, Test T → T ⊆ (K : Set G) → ∃ R A, Test R ∧ Test A ∧ T ⊆ R ∧ A * A ⊆ R ∧
    (A * (R ^ 3)).ncard ≤ A.ncard * D

variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]

theorem Packing.cuts {K : Subgroup G} (pk : Packing K D) (ha : BorelAction G X)
    (ht : Test T) (sub : T ⊆ K) :
    ∃ W : Fin (D+1) → Set X, ∃ d : ℕ,
      (∀ j, MeasurableSet (W j) ∧ Small T (W j) d) ∧ ∀ x, ∃ j, x ∈ W j := by
  obtain ⟨R,U,hr,hu,inc,sep,packing⟩ := pk T ht sub
  obtain ⟨Z,hZ,ind,cov⟩ := ha.net hr
  have color : Colorable (Adj (R^3)) Z (D+1) := by
    apply (ha.adj (hr.pow 3)).color hZ
    intro x _
    exact ind.count (fun _ h => h.1) U _ hu (hr.pow 3) sep x (fun _ h => h.2.1) packing
  obtain ⟨c,hc,good⟩ := color
  let B (j) := {z | z ∈ Z ∧ c z = j}
  have mb (j) : MeasurableSet (B j) := hZ.inter (hc j)
  refine ⟨fun j => tube R (B j), R.ncard, fun j => ⟨ha.tube R (mb j), ?_⟩, ?_⟩
  · apply small_of_points
    rintro x ⟨z,hz,e⟩
    have bound : AtMost (tube R {z}) R.ncard := by
      have hh : AtMost ({z} : Set X) 1 := ⟨finite_singleton z,(ncard_singleton _).le⟩
      simpa only [Nat.mul_one] using hh.tube hr.fin
    refine bound.sub ?_
    intro y p
    change Reach T (tube R (B j)) x y at p
    have s : Step R z y := by
      refine p.propagate (P := Step R z) e ?_
      rintro a b _ za ab ⟨w,hw,wb⟩
      have zw : Step (R ^ 3) z w := by
        rw [pow_succ, sq]
        exact ((wb.symm hr).comp (ab.mono inc)).comp za
      have eq : z = w := by_contra fun ne =>
        good z hz.1 w hw.1 ⟨zw,ne⟩ (hz.2.trans hw.2.symm)
      rwa [eq]
    exact ⟨z,rfl,s⟩
  · intro x
    obtain ⟨z,hz,e⟩ := cov x
    exact ⟨c z,z,⟨hz,rfl⟩,e.symm hr⟩

theorem Packing.barrier {K : Subgroup G} (pk : Packing K D) (ha : BorelAction G X)
    (S : Set G) (ht : Test T) (sub : T ⊆ K) :
    ∃ d, ∃ W : Fin (D+1) → Set X, Barrier S T d univ W := by
  obtain ⟨W,d,hW,cov⟩ := pk.cuts ha ht sub
  refine ⟨d,W,fun j => (hW j).1, fun _ => subset_univ _, fun j => (hW j).2, ?_⟩
  have e : remaining univ W = ∅ := by
    ext x
    exact iff_of_false (fun h => by
      obtain ⟨j,hj⟩ := cov x
      exact (remaining_iff.mp h).2 j hj) (fun h => h)
  rw [e]
  exact small_empty _ _

def Works (H K : Subgroup G) (X : Type*) [MulAction G X] [MeasurableSpace X] (q : ℕ) :=
  ∀ S : Set G, Test S → S ⊆ (H : Set G) → ∀ T : Set G, Test T → T ⊆ (K : Set G) →
    ∃ d, ∃ W : Fin q → Set X, Barrier S T d univ W

theorem Packing.works {K : Subgroup G} (pk : Packing K D) (ha : BorelAction G X) :
    Works K K X (D+1) := fun S _ _ _ ht sub => pk.barrier ha S ht sub

def allCaps (G : Type*) [Group G] : Caps G :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

theorem Packing.hyperfinite (pk : Packing (⊤ : Subgroup G) D) (ha : BorelAction G X) :
    Hyperfinite (MulAction.orbitRel G X).r := by
  refine hyperfinite_of_domain_covers ha (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ => ⟨0,mem_univ _⟩) ?_
  intro i
  refine ⟨allCaps G, 0, ?_⟩
  intro A _
  refine ⟨univ,D+1,trivial,?_⟩
  intro S _ _ T ht
  obtain ⟨W,d,hW,cov⟩ := pk.cuts ha ht (fun _ _ => Subgroup.mem_top _)
  exact ⟨1,Test.unit G,subset_univ _,fun _ => Eq,fun j => Fin.elim0 j,
    W,d,hW,fun x _ => .inr (cov x)⟩

end Weiss
end
end

/-! ## Poly -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

def Poly (F : Set G) (C d : ℕ) :=
  ∀ n : ℕ, (F ^ n).ncard ≤ C * (n+1) ^ d

def packingConstant (d : ℕ) := 7 * (7 * 7) ^ d

theorem Test.word {g : G} (hf : Test S) (h : g ∈ Subgroup.closure S) :
    ∃ n : ℕ, g ∈ S ^ n := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, by rwa [pow_one]⟩
  | one => exact ⟨0,one_mem_pow hf.one⟩
  | mul x y _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ik
    exact ⟨i+j, by rw [pow_add]; exact mul_mem_mul hi hj⟩
  | inv x _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,(hf.pow i).inv hi⟩

theorem Test.words (hf : Test S) (ht : T.Finite) (h : T ⊆ Subgroup.closure S) :
    ∃ n : ℕ, T ⊆ S ^ n := by
  choose! f ok using fun g (hg : g ∈ T) => hf.word (h hg)
  obtain ⟨n,hn⟩ := (ht.image f).bddAbove
  exact ⟨n,fun g hg => pow_subset_pow_right hf.one (hn (mem_image_of_mem _ hg)) (ok g hg)⟩

theorem Test.pow_closure (S : Set G) (n : ℕ) :
    S ^ n ⊆ Subgroup.closure S := by
  induction n with
  | zero => rw [pow_zero]; intro g h; rw [mem_one.mp h]; exact (Subgroup.closure S).one_mem
  | succ n ih =>
    rw [pow_succ]
    intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
    exact (Subgroup.closure S).mul_mem (ih ha) (Subgroup.subset_closure hb)

/-- A good multiplicative scale r can be chosen in a quadratic window. -/
theorem Poly.ratio {C d : ℕ} (h : Poly S C d) (hs : Test S) (L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧ r ≤ L * ((C+L+1) * 7) ∧
      (S ^ (7*r)).ncard ≤ (S ^ r).ncard * packingConstant d := by
  let n := Nat.log 7 (C+L+1) + 1
  have hpow : C+L+1 < 7 ^ n := Nat.lt_pow_succ_log_self (by decide) _
  have hmax : 7 ^ n ≤ (C+L+1)*7 := by
    unfold n
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
  let f (i : ℕ) := (S ^ (L * 7^i)).ncard
  let P := packingConstant d
  have small : f n < P ^ n := by
    have hn : 0 < 7 ^ n := by omega
    have ln : L * 7^n + 1 ≤ 7^n * 7^n := by
      calc
        _ ≤ L * 7^n + 7^n := Nat.add_le_add_left hn _
        _ = (L+1) * 7^n := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ C * (L * 7^n + 1) ^ d := h _
      _ ≤ C * (7^n * 7^n) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ln _)
      _ < 7^n * (7^n * 7^n) ^ d :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (Nat.mul_pos hn hn) _)
      _ = P ^ n := by
        unfold P packingConstant
        rw [mul_pow 7 ((7 * 7) ^ d), ← pow_mul, Nat.mul_comm d n, pow_mul, ← mul_pow 7 7 n]
  by_contra! bad
  have lower (i : ℕ) (hi : i ≤ n) : P ^ i ≤ f i := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact (hs.pow _).size
    | succ i ih =>
      have hi' : i ≤ n := by omega
      have le : L ≤ L * 7^i := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      have hi7 : 7^i ≤ (C+L+1)*7 :=
        (Nat.pow_le_pow_right (by decide : 0 < 7) hi').trans hmax
      have b := bad _ le (Nat.mul_le_mul_left _ hi7)
      rw [pow_succ]
      refine le_trans (Nat.mul_le_mul_right _ (ih hi')) ?_
      unfold f
      rw [show L * 7^(i+1) = 7 * (L * 7^i) by rw [pow_succ]; ac_rfl]
      exact b.le
  exact (not_lt_of_ge (lower n le_rfl)) small

theorem Poly.packing {C d : ℕ} (h : Poly S C d) (hs : Test S) :
    Packing (Subgroup.closure S) (packingConstant d) := by
  intro T ht sub
  obtain ⟨l,hl⟩ := hs.words ht.fin sub
  obtain ⟨r,hr,_,bound⟩ := h.ratio hs l
  refine ⟨S ^ (2*r),S ^ r,hs.pow _,hs.pow _,
    hl.trans (pow_subset_pow_right hs.one (by omega)),?_,?_⟩
  · rw [← pow_add, two_mul]
  · rw [← pow_mul, ← pow_add, show r + 2*r*3 = 7*r by omega]
    exact bound

end Weiss
end
end

/-! ## Conj -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise
open Subgroup commutatorElement

variable {G : Type*} [Group G] {K : Subgroup G}
variable {F U V W : Set G} {g a b : G} {c d i j n : ℕ}

/-- Upper central series considered in the original ambient group. -/
def Upper (K : Subgroup G) (c : ℕ) := (upperCentralSeries K c).map K.subtype

theorem upper_zero : Upper K 0 = ⊥ := by rw [Upper, upperCentralSeries_zero, Subgroup.map_bot]

theorem upper_mono (K : Subgroup G) : Monotone (Upper K) :=
  fun _ _ h => map_mono (upperCentralSeries_mono _ h)

theorem upper_sub (K : Subgroup G) (c) : Upper K c ≤ K := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem upper_full [Group.IsNilpotent K] : Upper K (Group.nilpotencyClass K) = K := by
  rw [Upper, upperCentralSeries_nilpotencyClass, Subgroup.map_top, subtype_range]

def corr (a b : G) := a⁻¹ * b⁻¹ * a * b
def conjBy (a b : G) := b⁻¹ * a * b

theorem swap_corr (a b : G) : b * a * corr a b = a * b := by unfold corr; group
theorem conj_corr (a b : G) : a * corr a b = conjBy a b := by unfold corr conjBy; group
theorem pull_corr (a b : G) : b * conjBy a b = a * b := by unfold conjBy; group
theorem conjBy_mul (a b y : G) : conjBy (a * b) y = conjBy a y * conjBy b y := by
  unfold conjBy; group
theorem conjBy_word (a b y : G) : conjBy a (b * y) = conjBy (conjBy a b) y := by
  unfold conjBy; group

theorem corr_mem (ha : a ∈ Upper K (c+1)) (hb : b ∈ K) : corr a b ∈ Upper K c := by
  obtain ⟨x,hx,rfl⟩ := ha
  let y : K := ⟨b,hb⟩
  refine ⟨⁅x⁻¹,y⁻¹⁆,mem_upperCentralSeries_succ_iff.mp ((upperCentralSeries K _).inv_mem hx) _,?_⟩
  rw [commutatorElement_def,inv_inv,inv_inv]
  rfl

def corrections (W F : Set G) : Set G := (fun p : G × G => corr p.1 p.2) '' (W ×ˢ F)

theorem corrections_mem (ha : a ∈ W) (hb : b ∈ F) : corr a b ∈ corrections W F :=
  ⟨(a,b),⟨ha,hb⟩,rfl⟩

theorem corrections_one (hw : 1 ∈ W) (hf : 1 ∈ F) : 1 ∈ corrections W F := by
  simpa only [corr, inv_one, one_mul] using corrections_mem hw hf

theorem corrections_sub (hw : W ⊆ (Upper K (c+1) : Set G)) (hf : F ⊆ (K : Set G)) :
    corrections W F ⊆ (Upper K c : Set G) := by
  rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
  exact corr_mem (hw ha) (hf hb)

theorem corrections_fin (hw : W.Finite) (hf : F.Finite) : (corrections W F).Finite :=
  (hw.prod hf).image _

theorem corrections_count (hw : W.Finite) (hf : F.Finite) :
    (corrections W F).ncard ≤ W.ncard * F.ncard :=
  (ncard_image_le (f := fun p : G × G => corr p.1 p.2) (hw.prod hf)).trans
    ncard_prod.le

theorem pow_combine (hv : (1 : G) ∈ V) (a' : a ∈ V ^ i) (b' : b ∈ V ^ j)
    (h : i+j ≤ n) : a*b ∈ V ^ n :=
  pow_subset_pow_right hv h (by rw [pow_add]; exact mul_mem_mul a' b')

/-- Moving one letter across a word costs a polynomial in the word length.
There is no fixed bound on the rank of the ambient nilpotent group. -/
theorem conjugates (hf : F.Finite) (h1 : 1 ∈ F) (hK : F ⊆ (K : Set G))
    (hw : W.Finite) (w1 : 1 ∈ W) (sub : W ⊆ (Upper K c : Set G)) :
    ∃ V : Set G, V.Finite ∧ 1 ∈ V ∧ V ⊆ (Upper K c : Set G) ∧
      V.ncard ≤ W.ncard * (F.ncard+1)^c ∧
      ∀ a ∈ W, ∀ n : ℕ, ∀ y ∈ F ^ n, conjBy a y ∈ V ^ ((n+1)^c) := by
  induction c generalizing W with
  | zero =>
    refine ⟨W,hw,w1,sub,by simp,?_⟩
    intro a ha n y _
    have mem : a ∈ Upper K 0 := sub ha
    rw [upper_zero, mem_bot] at mem
    simpa [conjBy,mem] using w1
  | succ c ih =>
    obtain ⟨V,hv,v1,vsub,count,conj⟩ :=
      ih (corrections_fin hw hf) (corrections_one w1 h1) (corrections_sub sub hK)
    let U := W ∪ V
    have u1 : 1 ∈ U := .inl w1
    refine ⟨U,hw.union hv,u1,union_subset sub
      (vsub.trans (show (Upper K c : Set G) ⊆ _ from upper_mono K (Nat.le_succ c))),?_,?_⟩
    · have pos : 1 ≤ (F.ncard+1)^c := Nat.one_le_pow _ _ (by omega)
      calc
        _ ≤ W.ncard + V.ncard := ncard_union_le _ _
        _ ≤ W.ncard * (F.ncard+1)^c + (W.ncard * F.ncard) * (F.ncard+1)^c :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
            (count.trans (Nat.mul_le_mul_right _ (corrections_count hw hf)))
        _ = _ := by
          rw [pow_succ, mul_assoc, ← mul_assoc W.ncard _ (F.ncard+1), Nat.mul_add,
            Nat.mul_one, Nat.add_comm]
          congr 1
          ac_rfl
    · intro a ha n
      induction n with
      | zero =>
        intro y hy
        rw [pow_zero, mem_one] at hy
        rw [hy]
        simpa only [conjBy,inv_one,one_mul,mul_one,zero_add,one_pow,pow_one] using
          (show a ∈ U from .inl ha)
      | succ n inn =>
        intro y hy
        rw [pow_succ'] at hy
        obtain ⟨b,hb,z,hz,rfl⟩ := mem_mul.mp hy
        rw [conjBy_word, ← conj_corr a b, conjBy_mul]
        have mem : conjBy (corr a b) z ∈ U ^ ((n+1)^c) :=
          pow_subset_pow_left (subset_union_right : V ⊆ U)
            (conj _ (corrections_mem ha hb) _ _ hz)
        apply pow_combine u1 (inn z hz) mem
        rw [pow_succ, pow_succ, ← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

end Weiss
end
end

/-! ## Peel -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise
open Subgroup commutatorElement

variable {G : Type*} [Group G] {K : Subgroup G}
variable {F U V W : Set G} {g a b : G} {c d i j n : ℕ}

variable {A : Set G} {t x y w : G} {k B : ℕ}

def Budget (F V : Set G) (n B : ℕ) :=
  ∀ x ∈ F, ∀ t ∈ F, ∀ k : ℕ, k ≤ 2*n → ∀ y ∈ F ^ k, conjBy (corr x t) y ∈ V ^ B

theorem Budget.move (h : Budget F V n B) (v1 : 1 ∈ V)
    (hx : x ∈ F) (ht : t ∈ F) (hy : y ∈ F ^ k) (hm : i+k ≤ 2*n) :
    ∃ z ∈ V ^ (i*B), x * t^i * y = t^i * x * y * z := by
  induction i with
  | zero => exact ⟨1,one_mem_pow v1,by simp⟩
  | succ i ih =>
    obtain ⟨z,hz,eq⟩ := ih (by omega)
    have hy' : t^i*y ∈ F ^ (i+k) := by rw [pow_add]; exact mul_mem_mul (pow_mem_pow ht) hy
    refine ⟨z * conjBy (corr x t) (t^i*y),
      pow_combine v1 hz (h x hx t ht _ (by omega) _ hy') (by rw [Nat.succ_mul]),?_⟩
    rw [pow_succ']
    calc
      _ = t * (x * t^i * y) * conjBy (corr x t) (t^i*y) := by
        unfold conjBy corr; group
      _ = _ := by rw [eq]; simp only [mul_assoc]

theorem Budget.peel (h : Budget F V n B) (v1 : 1 ∈ V) (h1 : 1 ∈ A)
    (hs : A ⊆ F) (ht : t ∈ F) (hk : k ≤ n) (hw : w ∈ (insert t A : Set G)^k) :
    ∃ i ≤ k, ∃ y ∈ A ^ k, ∃ z ∈ V ^ (k * n * B), w = t^i * y * z := by
  induction k generalizing w with
  | zero =>
    rw [pow_zero,mem_one] at hw
    exact ⟨0,le_rfl,1,one_mem_pow h1,1,one_mem_pow v1,by simp [hw]⟩
  | succ k ih =>
    rw [pow_succ'] at hw
    obtain ⟨x,hx,w,hw',rfl⟩ := mem_mul.mp hw
    obtain ⟨i,hi,y,hy,z,hz,rfl⟩ := ih (by omega) hw'
    rw [Nat.succ_mul, Nat.add_mul]
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact ⟨i+1,by omega,y,pow_subset_pow_right h1 (Nat.le_succ _) hy,z,
        pow_subset_pow_right v1 (Nat.le_add_right _ _) hz,by rw [pow_succ']; simp only [mul_assoc]⟩
    obtain ⟨u,hu,e⟩ := h.move v1 (hs hx) ht (pow_subset_pow_left hs hy) (by omega : i+k ≤ 2*n)
    refine ⟨i,by omega,x*y,by rw [pow_succ']; exact mul_mem_mul hx hy,u*z,
      pow_combine v1 hu hz ?_,?_⟩
    · rw [Nat.add_comm (i*B)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · rw [← mul_assoc,← mul_assoc,e]; simp only [mul_assoc]

theorem ncard_mul_upper (ha : A.Finite) (hv : V.Finite) :
    (A * V).ncard ≤ A.ncard * V.ncard := by
  rw [← ncard_prod]
  have e : A * V = (fun p : G × G => p.1 * p.2) '' (A ×ˢ V) := by
    ext a
    rw [mem_mul]
    exact ⟨fun ⟨x,hx,y,hy,r⟩ => ⟨(x,y),⟨hx,hy⟩,r⟩,
      fun ⟨⟨x,y⟩,⟨hx,hy⟩,r⟩ => ⟨x,hx,y,hy,r⟩⟩
  rw [e]
  exact ncard_image_le (f := fun p : G × G => p.1 * p.2) (ha.prod hv)

theorem Budget.forms (h : Budget F V n B) (v1 : 1 ∈ V) (f1 : 1 ∈ F)
    (ha : A.Finite) (hs : A ⊆ F) :
    ∃ P : Set G, P.Finite ∧ P.ncard ≤ (n+1)^A.ncard ∧
      (insert 1 A : Set G)^n ⊆ P * V^(A.ncard*n*n*B) := by
  induction A,ha using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,finite_singleton _,?_,?_⟩
    · rw [← Set.singleton_one, ncard_singleton, ncard_empty, pow_zero]
    · rw [insert_empty_eq, Set.singleton_one,one_pow,ncard_empty,Nat.zero_mul,
           Nat.zero_mul,Nat.zero_mul,pow_zero,one_mul]
  | @insert t A hn ha ih =>
    have ht := hs (mem_insert t A)
    have sub : A ⊆ F := (subset_insert t A).trans hs
    obtain ⟨P,hp,count,contain⟩ := ih sub
    let E : Set G := (fun i : ℕ => t^i) '' Iic n
    rw [ncard_insert_of_notMem hn ha]
    refine ⟨E * P, ((finite_Iic n).image _).mul hp,?_,?_⟩
    · rw [pow_succ']
      have card : E.ncard ≤ n+1 :=
        (ncard_image_le (f := fun i : ℕ => t ^ i) (finite_Iic n)).trans (ncard_Iic_nat n).le
      exact (ncard_mul_upper ((finite_Iic n).image _) hp).trans (Nat.mul_le_mul card count)
    · rw [insert_comm]
      intro w hw
      obtain ⟨i,hi,y,hy,z,hz,rfl⟩ :=
        h.peel v1 (mem_insert 1 A) (insert_subset f1 sub) ht le_rfl hw
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp (contain hy)
      have hu' : t^i*u ∈ E * P := mul_mem_mul (mem_image_of_mem _ (mem_Iic.mpr hi)) hu
      rw [← mul_assoc, mul_assoc _ v z,Nat.succ_mul,Nat.add_mul,Nat.add_mul, pow_add]
      exact mul_mem_mul hu' (mul_mem_mul hv hz)

/-- A uniform exponent, elementary in cardinality at each fixed class. -/
def deg : ℕ → ℕ → ℕ
  | 0, _ => 0
  | c+1, d => d + (d + 2 + 2*c) * deg c (d*d*(d+1)^c)

theorem pow_succ_lower (d : ℕ) (hn : 0 < n) : d+1 ≤ (n+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.mul_succ]
    have h := Nat.le_mul_of_pos_right ((n+1)^d) hn
    omega

theorem cost_ineq (d c : ℕ) (hn : 0 < n) :
    d*n*n*(2*n+1)^c + 1 ≤ (n+1)^(d+2+2*c) := by
  have hsq : 2*n+1 ≤ (n+1)^2 := by rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one,Nat.one_mul]; omega
  rw [pow_add, pow_add, pow_mul]
  let R := (n+1)^2 * (2*n+1)^c
  have hR : 1 ≤ R :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have sqle : n*n ≤ (n+1)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ d * R + R := Nat.add_le_add (by
      rw [Nat.mul_assoc d n]
      unfold R
      rw [← Nat.mul_assoc d ((n+1)^2)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sqle)) hR
    _ = ((d+1) * (n+1)^2) * (2*n+1)^c := by
      unfold R
      rw [← Nat.succ_mul, ← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (pow_succ_lower d hn))
      (Nat.pow_le_pow_left hsq _)

theorem finite_power (hv : V.Finite) (r : ℕ) : (V ^ r).Finite := by
  induction r with
  | zero => rw [pow_zero, ← singleton_one]; exact finite_singleton _
  | succ r ih => rw [pow_succ]; exact ih.mul hv

theorem upper_poly (hf : F.Finite) (h1 : 1 ∈ F) (hs : F ⊆ (Upper K c : Set G))
    (hc : F.ncard ≤ d) : Poly F 1 (deg c d) := by
  induction c generalizing F d with
  | zero =>
    rw [upper_zero] at hs
    have e : F = 1 := subset_antisymm (fun _ h => mem_one.mpr (mem_bot.mp (hs h)))
      (by rintro x hx; rw [mem_one.mp hx]; exact h1)
    intro n
    rw [e, one_pow, ← Set.singleton_one, ncard_singleton, deg,pow_zero,Nat.mul_one]
  | succ c ih =>
    have hk : F ⊆ (K : Set G) := fun _ h => upper_sub K _ (hs h)
    obtain ⟨V,hv,v1,sub,count,conj⟩ :=
      conjugates hf h1 hk (corrections_fin hf hf) (corrections_one h1 h1) (corrections_sub hs hk)
    have size : V.ncard ≤ d*d*(d+1)^c :=
      count.trans (Nat.mul_le_mul ((corrections_count hf hf).trans (Nat.mul_le_mul hc hc))
        (Nat.pow_le_pow_left (Nat.succ_le_succ hc) c))
    have small := ih hv v1 sub size
    intro n
    by_cases h : n = 0
    · rw [h,pow_zero, ← Set.singleton_one,ncard_singleton,Nat.zero_add,one_pow,Nat.mul_one]
    let B := (2*n+1)^c
    have hb : Budget F V n B := by
      intro x hx t ht k hk y hy
      exact pow_subset_pow_right v1 (Nat.pow_le_pow_left (Nat.succ_le_succ hk) _)
        (conj _ (corrections_mem hx ht) _ _ hy)
    obtain ⟨P,hp,cap,contain⟩ := hb.forms v1 h1 hf Subset.rfl
    rw [insert_eq_of_mem h1] at contain
    let r := F.ncard*n*n*B
    have hr : r+1 ≤ (n+1)^(d+2+2*c) := by
      refine le_trans ?_ (cost_ineq d c (by omega))
      exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hc)))
    have sml := small r
    rw [Nat.one_mul] at sml
    rw [Nat.one_mul,deg,pow_add,pow_mul]
    exact (ncard_le_ncard contain (hp.mul (finite_power hv r))).trans
      ((ncard_mul_upper hp (finite_power hv r)).trans
        (Nat.mul_le_mul (cap.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hc))
          (sml.trans (Nat.pow_le_pow_left hr _))))

theorem nil_poly [Group.IsNilpotent K] (hf : F.Finite) (h1 : 1 ∈ F)
    (hs : F ⊆ (K : Set G)) (hc : F.ncard ≤ d) :
    Poly F 1 (deg (Group.nilpotencyClass K) d) :=
  upper_poly (K := K) hf h1 (by rwa [upper_full]) hc

end Weiss
end
end
