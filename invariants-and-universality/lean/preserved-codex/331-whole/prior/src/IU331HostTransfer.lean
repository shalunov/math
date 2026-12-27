module

public import IUUniversalFirstLayer

/-!
# Universal colors on arbitrary copies, §3.3.1

Canonical-Equivalences.tex, lines 380–419, blob
1d028a0c2a0ed9245c28009f3adf898ee71ba9a0. The final theorem consumes
the independent §3.1.1 input `OneCopy` and a single `Reader` for the host's
actual HC invariant. Neither missing attachment is asserted here.
-/

@[expose] public section

namespace InvariantsUniversality.Universal
open InvariantsUniversality.Palette InvariantsUniversality.Layer Set

/-! ## The two spaces of enumerations -/

section
abbrev Xhat := {s : Set C // s.Countable}
abbrev Enum := {l : ListCode // (listed l).Infinite}

def asHat (l : ListCode) : Xhat := by
  refine ⟨listed l, (countable_range fun k => (l k).2).mono ?_⟩
  rintro _ ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

def asX (l : Enum) : X := ⟨listed l.val, (asHat l.val).property, l.property⟩

def inc : X ↪ Xhat where
  toFun x := ⟨x.val, x.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun y : Xhat => y.val) h)

def blank : ListCode := fun _ => (false, fun _ => false)

theorem listed_blank : listed blank = ∅ := by simp [listed, blank]

theorem asHat_surjective : Function.Surjective asHat := by
  intro s
  rcases s.val.eq_empty_or_nonempty with he | hn
  · exact ⟨blank, Subtype.ext (listed_blank.trans he.symm)⟩
  obtain ⟨f, hf⟩ := s.property.exists_eq_range hn
  refine ⟨fun i => (true, f i), Subtype.ext ?_⟩
  change listed _ = s.val
  rw [hf]
  ext r
  simp [listed, mem_range]

theorem asX_surjective : Function.Surjective asX := by
  intro x
  obtain ⟨l, hl⟩ := asHat_surjective (inc x)
  have he : listed l = x.val := congrArg Subtype.val hl
  exact ⟨⟨l, he.symm ▸ x.property.2⟩, Subtype.ext he⟩

/-- A finite range has a finite prefix containing a witness for each value. -/
theorem listed_finite_iff (l : ListCode) :
    (listed l).Finite ↔
      ∃ n : ℕ, ∀ i, (l i).1 = true → ∃ j ≤ n, (l j).1 = true ∧ (l j).2 = (l i).2 := by
  constructor
  · intro h
    have hw (r : listed l) : ∃ k, (l k).1 = true ∧ (l k).2 = r.val := r.property
    choose g hg using hw
    let := h.to_subtype
    obtain ⟨n, hn⟩ := (finite_range g).bddAbove
    refine ⟨n, fun i hi => ?_⟩
    let r : listed l := ⟨_, i, hi, rfl⟩
    exact ⟨g r, hn (mem_range_self r), hg r⟩
  · rintro ⟨n, h⟩
    refine ((finite_Iic n).image fun i => (l i).2).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, hj, _, he⟩ := h i hi
    exact ⟨j, hj, he⟩

theorem enum_borel : MeasurableSet {l : ListCode | (listed l).Infinite} := by
  have he : MeasurableSet {l : ListCode | (listed l).Finite} := by
    simp only [listed_finite_iff]
    refine mEx fun n => mAll fun i => MeasurableSet.imp ?_ ?_
    · exact measurableSet_eq_fun (measurable_pi_apply i).fst measurable_const
    · refine mEx fun j => (MeasurableSet.const (j ≤ n)).inter ?_
      refine MeasurableSet.inter (measurableSet_eq_fun (measurable_pi_apply j).fst measurable_const) ?_
      exact measurableSet_eq_fun (measurable_pi_apply j).snd (measurable_pi_apply i).snd
  exact he.compl

variable {T : Type*} [MeasurableSpace T]

theorem listed_subset_borel {f g : T → ListCode} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {t | listed (f t) ⊆ listed (g t)} := by
  have h (t : T) : listed (f t) ⊆ listed (g t) ↔
      ∀ i, (f t i).1 = true → (f t i).2 ∈ listed (g t) := by
    constructor
    · exact fun hs i hi => hs ⟨i, hi, rfl⟩
    · rintro hs _ ⟨i, hi, rfl⟩
      exact hs i hi
  simp only [h]
  refine mAll fun i => MeasurableSet.imp
    (measurableSet_eq_fun hf.eval.fst measurable_const) ?_
  refine mEx fun j => MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun hg.eval.fst measurable_const
  · exact measurableSet_eq_fun hg.eval.snd hf.eval.snd

theorem eq_enum_borel {f g : T → Enum} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {t | asX (f t) = asX (g t)} := by
  simp only [Subtype.ext_iff, asX, Set.Subset.antisymm_iff]
  exact (listed_subset_borel hf.subtype_coe hg.subtype_coe).inter
    (listed_subset_borel hg.subtype_coe hf.subtype_coe)

end

/-! ## Borel tests on quotient tuples and the host data -/

section
universe u v w

/-- A test on distinct quotient tuples, read on representatives. -/
def fiber {R Y D : Type*} (π : R → Y) {n : ℕ} (f : (Fin n ↪ Y) → D) (d : D) :
    Set (Fin n → R) :=
  {p | ∃ z : Fin n ↪ Y, (∀ i, z i = π (p i)) ∧ f z = d}

structure Test {R : Type u} {Y : Type v} [MeasurableSpace R] (π : R → Y) where
  n : ℕ
  pos : 0 < n
  eval : (Fin n ↪ Y) → Ordinal.{w}
  count : (range eval).Countable
  borel : ∀ a, MeasurableSet (fiber π eval a)

variable {R Y : Type*} [MeasurableSpace R] {π : R → Y}

omit [MeasurableSpace R] in
theorem fiber_pull {S Z D : Type*} {ρ : S → Z} {n : ℕ} (j : Z ↪ Y)
    (l : S → R) (h : ∀ p, π (l p) = j (ρ p)) (f : (Fin n ↪ Y) → D) (a : D) :
    fiber ρ (fun z => f (z.trans j)) a = (fun p i => l (p i)) ⁻¹' fiber π f a := by
  ext p
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨z.trans j, fun i => by rw [Function.Embedding.trans_apply, hz, h], he⟩
  · rintro ⟨z, hz, he⟩
    have e (i) : z i = j (ρ (p i)) := (hz i).trans (h _)
    let y : Fin n ↪ Z := ⟨fun i => ρ (p i), fun i k h' =>
      z.injective ((e i).trans ((congrArg j h').trans (e k).symm))⟩
    have heq : y.trans j = z := Function.Embedding.ext fun i => (e i).symm
    exact ⟨y, fun _ => rfl, (congrArg f heq).trans he⟩

def Test.pull {S Z : Type*} [MeasurableSpace S] {ρ : S → Z} (c : Test π)
    (j : Z ↪ Y) (l : S → R) (hm : Measurable l) (h : ∀ p, π (l p) = j (ρ p)) : Test ρ where
  n := c.n
  pos := c.pos
  eval z := c.eval (z.trans j)
  count := by
    apply c.count.mono
    rintro _ ⟨z, rfl⟩
    exact ⟨z.trans j, rfl⟩
  borel a := by
    rw [fiber_pull j l h c.eval a]
    exact (c.borel a).preimage (.of_eval fun i => hm.comp (measurable_pi_apply i))

/-- Countable relational diagrams, with one bit per symbol and finite tuple. -/
abbrev Diagram := List ℕ → ℕ → Bool

structure Host (R : Type u) (Y : Type v) [MeasurableSpace R] where
  standard : StandardBorelSpace R
  E : Setoid R
  eqBorel : MeasurableSet {p : R × R | E.r p.1 p.2}
  π : R → Y
  onto : Function.Surjective π
  quot : ∀ a b, π a = π b ↔ E.r a b
  model : R → Diagram
  modelBorel : Measurable model
  classifies : ∀ a b, E.r a b ↔ ∃ σ : Equiv.Perm ℕ, ∀ l, model a l = model b (l.map σ)
  β : Ordinal.{0}
  bound : Countable (Iio β)
  hc : R → Code β
  hcBorel : Measurable hc
  complete : ∀ a b, root (hc a) = root (hc b) ↔ E.r a b

noncomputable def Host.value (H : Host R Y) (y : Y) : Code H.β :=
  H.hc (Function.surjInv H.onto y)

theorem Host.rep (H : Host R Y) (p : R) : root (H.value (H.π p)) = root (H.hc p) :=
  (H.complete _ _).mpr ((H.quot _ _).mp (Function.surjInv_eq H.onto _))

theorem Host.inj (H : Host R Y) : Function.Injective (fun y => root (H.value y)) := by
  intro a b h
  have he := (H.quot _ _).mpr ((H.complete _ _).mp h)
  simpa only [Function.surjInv_eq] using he

end

/-! ## Descent under coordinate permutations -/

section
variable {Y U : Type*} {n : ℕ}

def reindex (σ : Equiv.Perm (Fin n)) (z : Fin n ↪ Y) : Fin n ↪ Y :=
  σ.symm.toEmbedding.trans z

noncomputable def descend (r : (Fin n ↪ Y) → Color n) (s : Set.powersetCard Y n) : Orbit n :=
  orbit (r (Function.surjInv (Set.powersetCard.ofFinEmb_surjective n Y) s))

theorem descend_apply (r : (Fin n ↪ Y) → Color n)
    (hr : ∀ σ z, r (reindex σ z) = σ • r z) (z : Fin n ↪ Y) :
    descend r (Set.powersetCard.ofFinEmb n Y z) = orbit (r z) := by
  let w := Function.surjInv (Set.powersetCard.ofFinEmb_surjective n Y)
    (Set.powersetCard.ofFinEmb n Y z)
  have h : Set.powersetCard.ofFinEmb n Y w = Set.powersetCard.ofFinEmb n Y z :=
    Function.surjInv_eq _ _
  have he : Set.range w = Set.range z := by
    rw [← Set.powersetCard.coe_ofFinEmb, h, Set.powersetCard.coe_ofFinEmb]
  let e := ((Equiv.ofInjective w w.injective).trans (Set.equivOfEq he)).trans
    (Equiv.ofInjective z z.injective).symm
  have hw : reindex e.symm z = w :=
    Function.Embedding.ext fun _ => Equiv.apply_ofInjective_symm z.injective _
  change orbit (r w) = _
  rw [← hw, hr]
  exact Quotient.sound ⟨e.symm, rfl⟩

theorem descend_onto (r : (Fin n ↪ Y) → Color n)
    (hr : ∀ σ z, r (reindex σ z) = σ • r z) (j : X ↪ Y)
    (he : ∀ z : Tuple n, r (z.trans j) = color z) :
    ∀ o : Orbit n, ∃ z : Tuple n, descend r (Set.powersetCard.ofFinEmb n Y (z.trans j)) = o := by
  intro o
  obtain ⟨z, hz⟩ := ((orbit_surjective n).comp (color_surjective n)) o
  exact ⟨z, by rw [descend_apply r hr, he]; exact hz⟩

theorem descend_factor (r : (Fin n ↪ Y) → Color n)
    (hr : ∀ σ z, r (reindex σ z) = σ • r z) (j : X ↪ Y)
    (he : ∀ z : Tuple n, r (z.trans j) = color z)
    (u : Set.powersetCard Y n → U) (f : Color n → U)
    (hf : ∀ z : Tuple n, u (Set.powersetCard.ofFinEmb n Y (z.trans j)) = f (r (z.trans j))) :
    ∃ F : Orbit n → U, ∀ z : Tuple n,
      u (Set.powersetCard.ofFinEmb n Y (z.trans j)) =
        F (descend r (Set.powersetCard.ofFinEmb n Y (z.trans j))) := by
  have hk (z : Tuple n) : u (Set.powersetCard.ofFinEmb n Y (z.trans j)) = f (color z) :=
    (hf z).trans (congrArg f (he z))
  have h : ∀ A B, MulAction.orbitRel (Equiv.Perm (Fin n)) (Color n) A B → f A = f B := by
    rintro _ B ⟨σ, rfl⟩
    obtain ⟨z, rfl⟩ := color_surjective n B
    change f (σ • color z) = f (color z)
    rw [← color_smul, ← hk, ← hk]
    apply congrArg u
    apply SetLike.coe_injective
    rw [Set.powersetCard.coe_ofFinEmb, Set.powersetCard.coe_ofFinEmb]
    exact σ.symm.surjective.range_comp (z.trans j)
  refine ⟨Quotient.lift f h, fun z => ?_⟩
  rw [descend_apply r hr]
  exact hf z

end

/-! ## Borel tests on finite subsets -/

section
universe u v w

/-- A test on unordered inputs, with Borel fibers on ordered representatives. -/
structure UTest {R : Type u} {Y : Type v} [MeasurableSpace R] (π : R → Y) where
  n : ℕ
  pos : 0 < n
  eval : Set.powersetCard Y n → Ordinal.{w}
  count : (range eval).Countable
  borel : ∀ a, MeasurableSet (fiber π (fun z : Fin n ↪ Y =>
    eval (Set.powersetCard.ofFinEmb n Y z)) a)

variable {R Y : Type*} [MeasurableSpace R] {π : R → Y}

def UTest.ordered (u : UTest π) : Test π where
  n := u.n
  pos := u.pos
  eval z := u.eval (Set.powersetCard.ofFinEmb u.n Y z)
  count := u.count.mono (range_comp_subset_range (Set.powersetCard.ofFinEmb u.n Y) u.eval)
  borel := u.borel

theorem descend_borel {n : ℕ} (r : (Fin n ↪ Y) → Color n)
    (hr : ∀ σ z, r (reindex σ z) = σ • r z)
    (hm : ∀ a, MeasurableSet (fiber π r a)) (o : Orbit n) :
    MeasurableSet (fiber π (fun z : Fin n ↪ Y =>
      descend r (Set.powersetCard.ofFinEmb n Y z)) o) := by
  have h : fiber π (fun z : Fin n ↪ Y => descend r (Set.powersetCard.ofFinEmb n Y z)) o =
      {p | ∃ a, orbit a = o ∧ p ∈ fiber π r a} := by
    ext p
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨r z, (descend_apply r hr z).symm.trans he, z, hz, rfl⟩
    · rintro ⟨a, ha, z, hz, rfl⟩
      exact ⟨z, hz, (descend_apply r hr z).trans ha⟩
  rw [h]
  exact mEx fun a => (MeasurableSet.const (orbit a = o)).inter (hm a)

end

/-! ## Copies induced by reductions and the fixed reader contract -/

section
variable {R Y : Type*} [MeasurableSpace R] {π : R → Y}

/-- The square on representatives and classes commutes. No measurable
section of either quotient is part of the data. -/
structure Copy (π : R → Y) where
  emb : X ↪ Y
  lift : Enum → R
  borel : Measurable lift
  comm : ∀ p, π (lift p) = emb (asX p)

theorem Copy.reduces (H : Host R Y) (J : Copy H.π) (p q : Enum) :
    H.E.r (J.lift p) (J.lift q) ↔ listed p.val = listed q.val := by
  rw [← H.quot, J.comm, J.comm, J.emb.injective.eq_iff, Subtype.ext_iff]
  rfl

/-- Start directly from an arbitrary Borel reduction of range equality. -/
noncomputable def ofReduction (H : Host R Y) (l : Enum → R) (hm : Measurable l)
    (hr : ∀ p q, H.E.r (l p) (l q) ↔ listed p.val = listed q.val) : Copy H.π := by
  let s := Function.surjInv asX_surjective
  have hs : ∀ a, asX (s a) = a := Function.surjInv_eq _
  have eq (p q) : H.π (l p) = H.π (l q) ↔ asX p = asX q := by
    rw [H.quot, hr, Subtype.ext_iff]
    rfl
  exact ⟨⟨fun a => H.π (l (s a)), fun a b h =>
    (hs a).symm.trans (((eq _ _).mp h).trans (hs b))⟩, l, hm,
    fun p => (eq _ _).mpr (hs _).symm⟩

noncomputable def roots (H : Host R Y) {n : ℕ} (z : Fin n ↪ Y) (i : Fin n) :=
  root (H.value (z i))

/-- Contract for the fixed reader on the host's actual pure invariant.
It says nothing about copies or realization. -/
structure Reader (H : Host R Y) where
  read : ∀ n, (Fin n ↪ Y) → Color n
  borel : ∀ n a, MeasurableSet (fiber H.π (read n) a)
  perm : ∀ n σ z, read n (reindex σ z) = σ • read n z
  first : ∀ {n} (z : Fin n ↪ Y) (ξ : Iio H.β), IsLeast (differing H.β (roots H z)) ξ →
    Function.Injective (slice (roots H z) ξ.val) →
    (read n z).val = closedShape (slice (roots H z) ξ.val)
  fallback : ∀ {n} (z : Fin n ↪ Y), n = 1 ∨ (∃ ξ : Iio H.β,
    IsLeast (differing H.β (roots H z)) ξ ∧ ¬ Function.Injective (slice (roots H z) ξ.val)) →
    (read n z).val = univ

noncomputable def nodes (H : Host R Y) (J : Copy H.π) (S : X) := H.value (J.emb S)

theorem nodes_rep (H : Host R Y) (J : Copy H.π) (p : Enum) :
    root (H.hc (J.lift p)) = root (nodes H J (asX p)) := by
  rw [nodes, ← J.comm, H.rep]

end

/-! ## The free support equation gives every column, in all finite arities -/

section
structure Free (g : X → Set C) where
  block : Finset C → Set C
  disjoint : ∀ {F G}, F ≠ G → Disjoint (block F) (block G)
  occurs : ∀ (S : X) w, w ∈ g S ↔ ∃ F : Finset C, (↑F : Set C) ⊆ S.val ∧ w ∈ block F
  rich : (∃ S T, g S ≠ g T) → ∀ F, (block F).Nonempty

variable {g : X → Set C} {n : ℕ}

/-- For each excluded position keep one point witnessing its exclusion. -/
theorem finite_inter (x : Fin n → Set C) (D : Set C) :
    ∃ F : Finset C, {i | ∀ r ∈ D, i ∈ column x r} = {i | (↑F : Set C) ⊆ x i} := by
  have h : ∀ i : {i // ¬ D ⊆ x i}, ∃ r ∈ D, r ∉ x i.val :=
    fun i => Set.not_subset.mp i.property
  choose r hr hn using h
  obtain ⟨F, hF⟩ := (Set.finite_range r).exists_finset_coe
  refine ⟨F, ?_⟩
  rw [hF]
  ext i
  change D ⊆ x i ↔ Set.range r ⊆ x i
  constructor
  · rintro hd _ ⟨j, rfl⟩
    exact hd (hr j)
  · intro hf
    by_contra hi
    exact hn ⟨i, hi⟩ (hf (Set.mem_range_self _))

theorem free_column (b : Free g) (z : Tuple n) {F : Finset C} {w : C} (hw : w ∈ b.block F) :
    column (fun i => g (z i)) w = {i | (↑F : Set C) ⊆ (z i).val} := by
  ext i
  change w ∈ g (z i) ↔ (↑F : Set C) ⊆ (z i).val
  rw [b.occurs]
  constructor
  · rintro ⟨G, hG, hw'⟩
    have h : G = F := by
      by_contra h
      exact Set.disjoint_left.mp (b.disjoint h) hw' hw
    exact h ▸ hG
  · exact fun h => ⟨F, h, hw⟩

theorem free_column_inter (b : Free g) (z : Tuple n) {F : Finset C} {w : C}
    (hw : w ∈ b.block F) :
    column (fun i => g (z i)) w = ⋂ r ∈ F, col z r := by
  rw [free_column b z hw]
  ext i
  rw [Set.mem_iInter₂]
  rfl

theorem free_column_full (b : Free g) (hv : ∃ S T, g S ≠ g T) (z : Tuple n) :
    ∃ w ∈ b.block ∅, column (fun i => g (z i)) w = Set.univ := by
  obtain ⟨w, hw⟩ := b.rich hv ∅
  exact ⟨w, hw, by simp [free_column_inter b z hw]⟩

/-- The output columns themselves already realize all the required intersections. -/
theorem free_range (b : Free g) (hv : ∃ S T, g S ≠ g T) (z : Tuple n) :
    insert ∅ (Set.range (column (fun i => g (z i)))) = shape z := by
  ext s
  constructor
  · rintro (rfl | ⟨w, rfl⟩)
    · exact (shape_good z).1
    rcases Set.eq_empty_or_nonempty (column (fun i => g (z i)) w) with h | ⟨i, hi⟩
    · exact Or.inl h
    obtain ⟨F, _, hw⟩ := (b.occurs (z i) w).mp hi
    exact Or.inr ⟨↑F, free_column b z hw⟩
  · rintro (rfl | ⟨D, rfl⟩)
    · exact Or.inl rfl
    obtain ⟨F, hF⟩ := finite_inter (fun i => (z i).val) D
    obtain ⟨w, hw⟩ := b.rich hv F
    exact Or.inr ⟨w, (free_column b z hw).trans hF.symm⟩

/-- A diagonal real misses every input. Its singleton support supplies an actual
empty column, even if every real belongs to some block. -/
theorem free_range_exact (b : Free g) (hv : ∃ S T, g S ≠ g T) (z : Tuple n) :
    Set.range (column (fun i => g (z i))) = shape z := by
  have hc : (⋃ i, (z i).val).Countable := Set.countable_iUnion fun i => (z i).property.1
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hc
  let r : C := fun k => !(f k k)
  have hr : r ∉ ⋃ i, (z i).val := by
    intro h
    obtain ⟨k, hk⟩ := hf h
    exact (Bool.eq_not_self _).mp (congrFun hk k)
  obtain ⟨w, hw⟩ := b.rich hv {r}
  have he : column (fun i => g (z i)) w = ∅ := by
    simp only [free_column b z hw, Finset.coe_singleton, Set.singleton_subset_iff]
    exact Set.eq_empty_of_forall_notMem fun i hi => hr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  exact (Set.insert_eq_of_mem (Set.mem_range.mpr ⟨w, he⟩)).symm.trans (free_range b hv z)

theorem free_shape {g : X → Set C} (b : Free g) (hv : ∃ S T, g S ≠ g T)
    {n : ℕ} (z : Tuple n) :
    closedShape (fun i => g (z i)) = shape z := by
  classical
  let x := fun i => g (z i)
  have h : Set.range (column x) = shape z := free_range_exact b hv z
  ext s
  constructor
  · rintro (rfl | ⟨D, rfl⟩)
    · exact (shape_good z).1
    obtain ⟨F, hF⟩ := finite_inter x D
    rw [hF]
    clear hF
    induction F using Finset.induction_on with
    | empty => simpa using (shape_good z).2.1
    | @insert w F _ ih =>
      have hw : column x w ∈ shape z := by
        rw [← h]
        exact Set.mem_range_self w
      simpa [Set.insert_subset_iff, Set.ofPred_and, column] using (shape_good z).2.2.1 _ hw _ ih
  · rw [← h]
    rintro ⟨w, rfl⟩
    exact Or.inr ⟨{w}, by ext i; simp [x]⟩

end

/-! ## The precise input from §3.1.1 -/

section
universe w
variable {R Y : Type*} [MeasurableSpace R] {π : R → Y}

/-- The input space of the common injection includes the finite and empty sets. -/
structure Thin where
  e : Xhat ↪ X
  lift : ListCode → Enum
  borel : Measurable lift
  comm : ∀ l, asX (lift l) = e (asHat l)
  preserves : ∀ (n : ℕ), 0 < n → ∀ z : Fin n → Xhat,
    shape (fun i => e (z i)) = closedShape (fun i => (z i).val)

def Thin.restrict (d : Thin) : X ↪ X := inc.trans d.e

def Copy.thin (J : Copy π) (d : Thin) : Copy π where
  emb := d.restrict.trans J.emb
  lift p := J.lift (d.lift p.val)
  borel := J.borel.comp (d.borel.comp measurable_subtype_coe)
  comm p := by rw [J.comm, d.comm]; rfl

def ListBorel (g : X → Set C) : Prop :=
  ∃ L : Enum → ListCode, Measurable L ∧ ∀ p, listed (L p) = g (asX p)

/-- The part of the free-block conclusion used here. -/
structure Blocks (g : X → Set C) (e : Xhat ↪ X) where
  block : Finset C → Set C
  disjoint : ∀ {F G}, F ≠ G → Disjoint (block F) (block G)
  occurs : ∀ (S : Xhat) w, w ∈ g (e S) ↔ ∃ F : Finset C, (↑F : Set C) ⊆ S.val ∧ w ∈ block F
  rich : (∃ S T, g (e S) ≠ g (e T)) → ∀ F, (block F).Nonempty

def Blocks.restrict {g : X → Set C} {d : Thin} (b : Blocks g d.e) :
    Free (fun S => g (d.restrict S)) where
  block := b.block
  disjoint := b.disjoint
  occurs S := b.occurs (inc S)
  rich := by
    rintro ⟨S, T, h⟩
    exact b.rich ⟨inc S, inc T, h⟩

/-- Independent §3.1.1 input projected to one unary list and countably
many ordinal tests. No host, reader, realization or final factor appears. -/
def OneCopy : Prop :=
  ∀ (I : Type) [Countable I] (c : I → Test.{0,0,w} asX) (g : X → Set C),
    (∀ S, (g S).Countable) → ListBorel g →
    ∃ d : Thin, (∀ i (z t : Fin (c i).n ↪ Xhat),
      closedShape (fun k => (z k).val) = closedShape (fun k => (t k).val) →
      (c i).eval (z.trans d.e) = (c i).eval (t.trans d.e)) ∧ Nonempty (Blocks g d.e)

/-- Restrict the common injection to countably infinite inputs and allow
a countable index type in any universe. -/
theorem stabilize (one : OneCopy.{w}) {I : Type*} [Countable I]
    (c : I → Test.{0,0,w} asX) (g : X → Set C) (hc : ∀ S, (g S).Countable) (hm : ListBorel g) :
    ∃ d : Thin, (∀ i (z t : Tuple (c i).n), shape z = shape t →
      (c i).eval (z.trans d.restrict) = (c i).eval (t.trans d.restrict)) ∧
      Nonempty (Free (fun S => g (d.restrict S))) := by
  let e := equivShrink.{0} I
  let : Countable (Shrink.{0} I) := e.symm.injective.countable
  obtain ⟨d, h, ⟨b⟩⟩ := one _ (fun i => c (e.symm i)) g hc hm
  refine ⟨d, ?_, ⟨b.restrict (d := d)⟩⟩
  intro i
  obtain ⟨k, rfl⟩ := e.symm.surjective i
  exact fun z t he => h k (z.trans inc) (t.trans inc) he

end

/-! ## Composition on sets and on representatives -/

section
variable {R Y : Type*} [MeasurableSpace R] {π : R → Y}

/-- A shape-preserving reparametrization, also witnessed at the level of lifts. -/
def Further (J K : Copy π) : Prop :=
  ∃ (k : X ↪ X) (L : Enum → Enum), Measurable L ∧ (∀ p, asX (L p) = k (asX p)) ∧
    (∀ (n : ℕ), 0 < n → ∀ z : Fin n → X, shape (fun i => k (z i)) = shape z) ∧
    K.emb = k.trans J.emb ∧ K.lift = J.lift ∘ L

theorem twoPass (J : Copy π) (a b : Thin) : Further J ((J.thin a).thin b) := by
  refine ⟨b.restrict.trans a.restrict, fun p => a.lift (b.lift p.val).val,
    a.borel.comp (measurable_subtype_coe.comp (b.borel.comp measurable_subtype_coe)),
    ?_, ?_, rfl, rfl⟩
  · intro p
    have eq (q : Enum) : asX (a.lift q.val) = a.restrict (asX q) := a.comm _
    rw [eq, b.comm]
    rfl
  · intro n hn z
    exact (a.preserves n hn (fun i => inc (b.restrict (z i)))).trans
      (b.preserves n hn (fun i => inc (z i)))

theorem Further.subset {J K : Copy π} (h : Further J K) : range K.emb ⊆ range J.emb := by
  obtain ⟨k, _, _, _, _, he, _⟩ := h
  rw [he]
  exact range_comp_subset_range k J.emb

end

/-! ## From equality on pair shapes to the unary alternative -/

section
def pair (a b : X) (h : a ≠ b) : Tuple 2 where
  toFun i := if i = 0 then a else b
  inj' := by
    change ∀ i j : Fin 2, (if i = 0 then a else b) = (if j = 0 then a else b) → i = j
    simp [Fin.forall_fin_two, h, h.symm]

theorem x_nontrivial : Nontrivial X := by
  let z : Tuple 2 := realize ⟨univ, full_good 2⟩
  exact ⟨z 0, z 1, z.injective.ne (by decide)⟩

theorem fresh (a b : X) : ∃ c : X, Disjoint (a.val ∪ b.val) c.val := by
  have h : (a.val ∪ b.val)ᶜ.Infinite := by
    intro hf
    have hc := (a.property.1.union b.property.1).union hf.countable
    rw [union_compl_self] at hc
    obtain ⟨g, hg⟩ := hc.exists_eq_range univ_nonempty
    have hd : (fun i => !(g i i)) ∈ range g := hg ▸ mem_univ _
    obtain ⟨i, hi⟩ := hd
    exact Bool.not_ne_self _ (congrFun hi i).symm
  obtain ⟨s, hs, hc, hi⟩ := h.exists_subset_countable_infinite
  exact ⟨⟨s, hc, hi⟩, subset_compl_iff_disjoint_left.mp hs⟩

/-- An identified pair propagates along either inclusion edges or disjointness edges. -/
theorem unary {U : Type*} (f : X → U)
    (he : ∀ z w : Tuple 2, shape z = shape w →
      (f (z 0) = f (z 1) ↔ f (w 0) = f (w 1))) :
    (∀ a b, f a = f b) ∨ Function.Injective f := by
  by_cases hi : Function.Injective f
  · exact Or.inr hi
  left
  by_cases hc : ∃ a b : X, a ≠ b ∧ a.val ⊆ b.val ∧ f a = f b
  · obtain ⟨a, b, hab, ab, h⟩ := hc
    have ba : ¬ b.val ⊆ a.val := fun e => hab (Subtype.ext (ab.antisymm e))
    have eq {x y : X} (xy : x.val ⊆ y.val) : f x = f y := by
      by_cases hxy : x = y
      · exact congrArg f hxy
      have yx : ¬ y.val ⊆ x.val := fun e => hxy (Subtype.ext (xy.antisymm e))
      exact (he (pair a b hab) (pair x y hxy)
        ((pair_shape_eq _ _).mpr ⟨iff_of_true ab xy, iff_of_false ba yx⟩)).mp h
    intro x y
    let z : X := ⟨x.val ∪ y.val, x.property.1.union y.property.1,
      x.property.2.mono subset_union_left⟩
    exact (eq (y := z) subset_union_left).trans (eq (y := z) subset_union_right).symm
  · obtain ⟨a, b, h, hab⟩ := Function.not_injective_iff.mp hi
    have ab : ¬ a.val ⊆ b.val := fun e => hc ⟨a, b, hab, e, h⟩
    have ba : ¬ b.val ⊆ a.val := fun e => hc ⟨b, a, hab.symm, e, h.symm⟩
    have ns {x y : X} (hd : Disjoint x.val y.val) : ¬ x.val ⊆ y.val := by
      obtain ⟨p, hp⟩ := x.property.2.nonempty
      exact fun e => disjoint_left.mp hd hp (e hp)
    have eq {x y : X} (hd : Disjoint x.val y.val) : f x = f y := by
      have hxy : x ≠ y := fun e => ns hd (e ▸ Subset.rfl)
      exact (he (pair a b hab) (pair x y hxy)
        ((pair_shape_eq _ _).mpr ⟨iff_of_false ab (ns hd), iff_of_false ba (ns hd.symm)⟩)).mp h
    intro x y
    obtain ⟨z, hz⟩ := fresh x y
    exact (eq (hz.mono_left subset_union_left)).trans (eq (hz.mono_left subset_union_right)).symm

end

/-! ## Borel ordinal flags for all ranks -/

section
universe w u v
variable {R : Type u} {Y : Type v} [MeasurableSpace R]

/-- Equality of the two rank layers, tested on distinct inputs of the given copy. -/
noncomputable def layerTest (H : Host R Y) (J : Copy H.π) (ξ : Iio H.β) :
    Test.{0,0,w} asX := by
  classical
  let L (x : X) := layer (root (nodes H J x)) ξ.val
  let c (z : Tuple 2) : Ordinal.{w} := if L (z 0) = L (z 1) then 1 else 0
  refine ⟨2, by decide, c, ?_, ?_⟩
  · apply ((countable_singleton (0 : Ordinal.{w})).insert 1).mono
    rintro _ ⟨z, rfl⟩
    unfold c
    split <;> simp
  · intro a
    let := H.bound
    have hm (i : Fin 2) : Measurable fun p : Fin 2 → Enum => H.hc (J.lift (p i)) :=
      H.hcBorel.comp (J.borel.comp (measurable_pi_apply i))
    have he : MeasurableSet {p : Fin 2 → Enum | L (asX (p 0)) = L (asX (p 1))} := by
      simp only [L, ← nodes_rep]
      exact layer_eq_test (hm 0) (hm 1) ξ
    have hi : MeasurableSet {p : Fin 2 → Enum | Function.Injective fun i => asX (p i)} := by
      change MeasurableSet {p : Fin 2 → Enum | ∀ i j, asX (p i) = asX (p j) → i = j}
      exact mAll fun i => mAll fun j =>
        (eq_enum_borel (measurable_pi_apply i) (measurable_pi_apply j)).imp (.const _)
    have hf : fiber asX c a =
        {p : Fin 2 → Enum | (Function.Injective fun i => asX (p i)) ∧
          (if L (asX (p 0)) = L (asX (p 1)) then 1 else 0) = a} := by
      ext p
      constructor
      · rintro ⟨z, hz, hv⟩
        refine ⟨fun i j h => z.injective ((hz i).trans (h.trans (hz j).symm)), ?_⟩
        rwa [← hz, ← hz]
      · rintro ⟨hp, hv⟩
        exact ⟨⟨fun i => asX (p i), hp⟩, fun _ => rfl, hv⟩
    rw [hf]
    simp only [ite_eq_iff]
    exact hi.inter ((he.inter (.const (1 = a))).union (he.compl.inter (.const (0 = a))))

theorem layerTest_eq (H : Host R Y) (J : Copy H.π) (ξ : Iio H.β) (z : Tuple 2) :
    (layerTest.{w} H J ξ).eval z = 1 ↔
      layer (root (nodes H J (z 0))) ξ.val = layer (root (nodes H J (z 1))) ξ.val := by
  simp [layerTest]

end

/-! ## First application and selection on the physical HC invariant -/

section
universe w
variable {R Y : Type*} [MeasurableSpace R] {H : Host R Y}

def Alternatives (H : Host R Y) (J : Copy H.π) : Prop :=
  ∀ ξ : Iio H.β, (∀ s t, layer (root (nodes H J s)) ξ = layer (root (nodes H J t)) ξ) ∨
    Function.Injective fun t => layer (root (nodes H J t)) ξ

theorem unaryPass (one : OneCopy.{w}) (H : Host R Y) (J : Copy H.π) :
    ∃ d : Thin, Alternatives H (J.thin d) := by
  let : Countable (Iio H.β) := H.bound
  obtain ⟨d, hs, _⟩ := stabilize one (layerTest.{w} H J) (fun _ => ∅)
    (fun _ => countable_empty) ⟨fun _ => blank, measurable_const, fun _ => listed_blank⟩
  refine ⟨d, fun ξ => unary (fun a => layer (root (nodes H (J.thin d) a)) ξ) ?_⟩
  intro z t he
  exact (layerTest_eq.{w} H J ξ (z.trans d.restrict)).symm.trans
    ((iff_of_eq (congrArg (· = 1) (hs ξ z t he))).trans (layerTest_eq.{w} H J ξ (t.trans d.restrict)))

/-- The selected ordinal, its common lower pool and the actual real coding
are shared by all arities. -/
structure Selected (H : Host R Y) (r : Reader H) (J : Copy H.π) (ξ : Iio H.β)
    (h : X → Set C) : Prop where
  lower : ∀ η : Iio H.β, η < ξ → ∀ s t,
    layer (root (nodes H J s)) η = layer (root (nodes H J t)) η
  inj : Function.Injective fun t => layer (root (nodes H J t)) ξ
  coding : ∃ P : Set V, P.Countable ∧ (∀ t, P = ⋃ η < ξ.val, layer (root (nodes H J t)) η) ∧
    (∀ t, layer (root (nodes H J t)) ξ ⊆ supported P) ∧ ∃ f : V → C,
    Set.InjOn f (supported P) ∧ ∀ t, h t = f '' layer (root (nodes H J t)) ξ.val
  injList : Function.Injective h
  count : ∀ S, (h S).Countable
  borel : ListBorel h
  eqn : ∀ n, 0 < n → ∀ z : Tuple n,
    (r.read n (z.trans J.emb)).val = closedShape (fun i => h (z i))

variable {J : Copy H.π} {r : Reader H} {ξ : Iio H.β} {h : X → Set C}

theorem Selected.first (s : Selected H r J ξ h) {n : ℕ} (hn : 2 ≤ n) (z : Tuple n) :
    IsLeast (differing H.β (roots H (z.trans J.emb))) ξ ∧
    Function.Injective (slice (roots H (z.trans J.emb)) ξ.val) :=
  ⟨selected_difference (nodes H J) s.lower s.inj hn z, s.inj.comp z.injective⟩

theorem Selected.thin (s : Selected H r J ξ h) (d : Thin) :
    Selected H r (J.thin d) ξ (fun a => h (d.restrict a)) := by
  refine ⟨fun η l a b => s.lower η l (d.restrict a) (d.restrict b), s.inj.comp d.restrict.injective,
    ?_, s.injList.comp d.restrict.injective, fun a => s.count (d.restrict a), ?_,
    fun n hn z => s.eqn n hn (z.trans d.restrict)⟩
  · obtain ⟨P, hc, hp, hu, f, hi, he⟩ := s.coding
    exact ⟨P, hc, fun a => hp (d.restrict a), fun a => hu (d.restrict a), f, hi,
      fun a => he (d.restrict a)⟩
  · obtain ⟨L, hL, e⟩ := s.borel
    exact ⟨fun p => L (d.lift p.val), hL.comp (d.borel.comp measurable_subtype_coe),
      fun p => by rw [e, d.comm]; rfl⟩

/-- Consume the retained first-layer result. Use the reader on the same
physical roots, including its unary fallback. -/
theorem selectLayer (r : Reader H) (J : Copy H.π) (hd : Alternatives H J) :
    ∃ ξ h, Selected H r J ξ h := by
  let : Nontrivial X := x_nontrivial
  let : Countable (Iio H.β) := H.bound
  obtain ⟨ξ, hξ, hl, P, hc, hp, hu, f, h, l, hf, hi, he, hcount, hm, hre, ht⟩ :=
    first_readout (nodes H J) (H.inj.comp J.emb.injective) hd
  refine ⟨ξ, h, hl, hξ.1, ⟨P, hc, hp, hu, f, hf, he⟩, hi, hcount,
    lift_on_enumerations hm hre asX (fun p => H.hc (J.lift p))
      (H.hcBorel.comp J.borel) (nodes_rep H J), ?_⟩
  intro n hn z
  rw [← ht n z, codeColor]
  by_cases h1 : n = 1
  · subst n
    rw [r.fallback _ (Or.inl rfl), readout_unary]
  · have hdif : IsLeast (differing H.β (roots H (z.trans J.emb))) ξ := selected_difference (nodes H J) hl hξ.1 (by omega : 2 ≤ n) z
    have inj : Function.Injective (slice (roots H (z.trans J.emb)) ξ.val) :=
      hξ.1.comp z.injective
    refine (r.first (z.trans J.emb) ξ hdif inj).trans ?_
    exact (readout_of_injective (x := roots H (z.trans J.emb)) (ξ := ξ) (fun η e i j => hl η e (z i) (z j)) inj).symm

end

/-! ## Second application and exact colors on one copy -/

section
universe w
variable {R Y : Type*} [MeasurableSpace R] {H : Host R Y} {r : Reader H}
    {K : Copy H.π} {n : ℕ}

/-- Data obtained on the single final copy. -/
def Aligned (r : Reader H) (K : Copy H.π) : Prop :=
  ∃ ξ h, Selected H r K ξ h ∧ Nonempty (Free h)

theorem Selected.varies {ξ : Iio H.β} {h : X → Set C} (s : Selected H r K ξ h) :
    ∃ S T, h S ≠ h T := by
  let : Nontrivial X := x_nontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨a, b, s.injList.ne hab⟩

theorem Aligned.columns (a : Aligned r K) :
    ∃ ξ h, Selected H r K ξ h ∧ ∀ n, 0 < n → ∀ z : Tuple n,
      range (column (fun i => h (z i))) = shape z ∧
      closedShape (fun i => h (z i)) = shape z ∧
      Good (closedShape (fun i => h (z i))) := by
  obtain ⟨ξ, h, s, ⟨b⟩⟩ := a
  refine ⟨ξ, h, s, fun _ _ z => ⟨free_range_exact b s.varies z, free_shape b s.varies z, ?_⟩⟩
  rw [free_shape b s.varies]
  exact shape_good z

theorem Aligned.exactColor (a : Aligned r K) (hn : 0 < n) (z : Tuple n) :
    r.read n (z.trans K.emb) = color z := by
  obtain ⟨_, _, s, hc⟩ := a.columns
  exact Subtype.ext ((s.eqn n hn z).trans (hc n hn z).2.1)

theorem Aligned.natural (a : Aligned r K) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (z : Tuple n) :
    r.read n (reindex σ (z.trans K.emb)) = color (σ • z) := by
  rw [r.perm, a.exactColor hn, color_smul]

theorem Aligned.realizes (a : Aligned r K) (hn : 0 < n) (A : Color n) :
    r.read n ((realize A).trans K.emb) = A :=
  (a.exactColor hn _).trans (Subtype.ext (shape_realize A))

theorem Aligned.unordered (a : Aligned r K) (hn : 0 < n) :
    ∀ o : Orbit n, ∃ z : Tuple n,
      descend (r.read n) (Set.powersetCard.ofFinEmb n Y (z.trans K.emb)) = o :=
  descend_onto (r.read n) (r.perm n) K.emb (a.exactColor hn)

/-- Extend the factor to *all* set families by zero off the printed palette.
On every valid color there is a canonical tuple from the retained pool construction. -/
noncomputable def answer (K : Copy H.π) (c : Test.{_,_,w} H.π) (A : Family c.n) :
    Ordinal.{w} := by
  classical
  exact if h : Good A then c.eval ((realize ⟨A, h⟩).trans K.emb) else 0

theorem through (a : Aligned r K) (c : Test H.π)
    (hs : ∀ z t : Tuple c.n, shape z = shape t →
      c.eval (z.trans K.emb) = c.eval (t.trans K.emb)) (z : Tuple c.n) :
    c.eval (z.trans K.emb) = answer K c (r.read c.n (z.trans K.emb)).val := by
  classical
  rw [a.exactColor c.pos, answer, dite_eq_left (color z).property]
  exact hs z (realize (color z)) (shape_realize (color z)).symm

/-- Two applications of the independent common-copy theorem. The second
takes the selected list and every pulled-back ordinal test together. -/
theorem orderedTransfer (one : OneCopy.{w}) (r : Reader H) (J : Copy H.π)
    {I : Type*} [Countable I] (c : I → Test.{_,_,w} H.π) :
    ∃ K : Copy H.π, Further J K ∧ Aligned r K ∧
      ∀ i (z : Tuple (c i).n), (c i).eval (z.trans K.emb) =
        answer K (c i) (r.read (c i).n (z.trans K.emb)).val := by
  obtain ⟨d, hd⟩ := unaryPass one H J
  let J₁ := J.thin d
  obtain ⟨ξ, h, s⟩ := selectLayer r J₁ hd
  let t := fun i => (c i).pull (ρ := asX) J₁.emb J₁.lift J₁.borel J₁.comm
  obtain ⟨b, hs, hb⟩ := stabilize one t h s.count s.borel
  have a : Aligned r (J₁.thin b) := ⟨ξ, _, s.thin b, hb⟩
  exact ⟨J₁.thin b, twoPass J d b, a, fun i => through a (c i) (hs i)⟩

end

/-! ## Simultaneous ordered and unordered factors on the full range -/

section
universe w
variable {R Y : Type*} [MeasurableSpace R] {H : Host R Y} {r : Reader H}
    {K : Copy H.π} {n : ℕ}

/-- Move from the parametrization to arbitrary actual host tuples on its range. -/
theorem onRange (K : Copy H.π) (z : Fin n ↪ Y) (hz : range z ⊆ range K.emb) :
    ∃ t : Tuple n, t.trans K.emb = z := by
  have he : ∀ i, ∃ x, K.emb x = z i := fun i => hz (mem_range_self _)
  choose t ht using he
  exact ⟨⟨t, fun i j e => z.injective ((ht i).symm.trans
    ((congrArg K.emb e).trans (ht j)))⟩, Function.Embedding.ext ht⟩

theorem onSet (K : Copy H.π) (s : Set.powersetCard Y n) (hs : (s : Set Y) ⊆ range K.emb) :
    ∃ t : Tuple n, Set.powersetCard.ofFinEmb n Y (t.trans K.emb) = s := by
  obtain ⟨z, rfl⟩ := Set.powersetCard.ofFinEmb_surjective n Y s
  rw [Set.powersetCard.coe_ofFinEmb] at hs
  obtain ⟨t, rfl⟩ := onRange K z hs
  exact ⟨t, rfl⟩

/-- Both prescribed families use exactly the same further copy. -/
def Factors (r : Reader H) (K : Copy H.π) {I D : Type*}
    (c : I → Test.{_,_,w} H.π) (u : D → UTest.{_,_,w} H.π) : Prop :=
  ∃ (f : ∀ i, Color (c i).n → Ordinal.{w}) (g : ∀ j, Orbit (u j).n → Ordinal.{w}),
    (∀ i (z : Fin (c i).n ↪ Y), range z ⊆ range K.emb →
      (c i).eval z = f i (r.read (c i).n z)) ∧
    (∀ j (s : Set.powersetCard Y (u j).n), (s : Set Y) ⊆ range K.emb →
      (u j).eval s = g j (descend (r.read (u j).n) s))

theorem simultaneous (one : OneCopy.{w}) (r : Reader H) (J : Copy H.π)
    {I D : Type*} [Countable I] [Countable D]
    (c : I → Test.{_,_,w} H.π) (u : D → UTest.{_,_,w} H.π) :
    ∃ K : Copy H.π, Further J K ∧ Aligned r K ∧ Factors r K c u := by
  obtain ⟨K, sub, a, h⟩ := orderedTransfer one r J (Sum.elim c (fun j => (u j).ordered))
  have hu (j : D) := descend_factor (r.read (u j).n) (r.perm _) K.emb
    (a.exactColor (u j).pos) (u j).eval (fun A => answer K (u j).ordered A.val) (h (.inr j))
  choose g hg using hu
  refine ⟨K, sub, a, (fun i A => answer K (c i) A.val), g, ?_, ?_⟩
  · intro i z hz
    obtain ⟨t, rfl⟩ := onRange K z hz
    exact h (.inl i) t
  · intro j s hs
    obtain ⟨t, rfl⟩ := onSet K s hs
    exact hg j t

end

/-! ## Consequences on actual tuples and on incidence pools -/

section
variable {R Y : Type*} [MeasurableSpace R] {H : Host R Y} {r : Reader H} {K : Copy H.π}

/-- Every ordered tuple of distinct classes in the final range sees this
same least differing layer, except for the unary fallback. -/
theorem Aligned.physical (a : Aligned r K) :
    ∃ ξ h, Selected H r K ξ h ∧
      IsLeast {η : Iio H.β | Function.Injective fun t => layer (root (nodes H K t)) η} ξ ∧
      (∀ z : Fin 1 ↪ Y, (r.read 1 z).val = univ) ∧
      ∀ n, 2 ≤ n → ∀ z : Fin n ↪ Y, range z ⊆ range K.emb →
        IsLeast (differing H.β (roots H z)) ξ ∧
        Function.Injective (slice (roots H z) ξ.val) ∧
        (r.read n z).val = closedShape (slice (roots H z) ξ.val) := by
  obtain ⟨ξ, h, s, _⟩ := a
  refine ⟨ξ, h, s, ⟨s.inj, ?_⟩, fun z => r.fallback z (.inl rfl), ?_⟩
  · intro η hη
    let : Nontrivial X := x_nontrivial
    obtain ⟨x, y, he⟩ := exists_pair_ne X
    exact le_of_not_gt fun e => he (hη (s.lower η e x y))
  · intro n hn z hz
    obtain ⟨t, rfl⟩ := onRange K z hz
    obtain ⟨hd, hi⟩ := s.first hn t
    exact ⟨hd, hi, r.first _ ξ hd hi⟩

/-- For the actual incidence pools the raw columns and the fixed host
color agree simultaneously, for every allowable family. -/
theorem Aligned.pools (a : Aligned r K) :
    ∃ ξ h, Selected H r K ξ h ∧ ∀ n, 0 < n → ∀ A : Color n,
      range (col (realize A)) = A.val ∧
      range (column (fun i => h (realize A i))) = A.val ∧
      r.read n ((realize A).trans K.emb) = A := by
  obtain ⟨ξ, h, s, hc⟩ := a.columns
  exact ⟨ξ, h, s, fun n hn A => ⟨occurrences A,
    (hc n hn (realize A)).1.trans (shape_realize A), a.realizes hn A⟩⟩

end

/-! ## Every original copy and the ZFC conclusion with explicit inputs -/

section
universe w
variable {R Y : Type*} [MeasurableSpace R] {H : Host R Y} {r : Reader H}
    {J K : Copy H.π} {n : ℕ}

theorem fiber_invariant (H : Host R Y) {D : Type*} (f : (Fin n ↪ Y) → D) (a : D)
    {p q : Fin n → R} (h : ∀ i, H.E.r (p i) (q i)) :
    p ∈ fiber H.π f a ↔ q ∈ fiber H.π f a := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨z, fun i => (hz i).trans ((H.quot _ _).mpr (h i)), he⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z, fun i => (hz i).trans ((H.quot _ _).mpr (h i)).symm, he⟩

/-- The witnesses are tuples on the original copy. Their input colors
also agree with their host colors. -/
def Realizes (r : Reader H) (J : Copy H.π) : Prop :=
  ∀ n, 0 < n →
    (∀ A : Color n, ∃ z : Tuple n, color z = A ∧ r.read n (z.trans J.emb) = A) ∧
    (∀ o : Orbit n, ∃ z : Tuple n, orbit (color z) = o ∧
      descend (r.read n) (Set.powersetCard.ofFinEmb n Y (z.trans J.emb)) = o)

theorem allColors (sub : Further J K) (a : Aligned r K) : Realizes r J := by
  obtain ⟨k, _, _, _, hk, he, _⟩ := sub
  intro n hn
  have ho (A : Color n) : ∃ z : Tuple n, color z = A ∧ r.read n (z.trans J.emb) = A := by
    refine ⟨(realize A).trans k, Subtype.ext ((hk n hn (realize A)).trans (shape_realize A)), ?_⟩
    have eq := a.realizes hn A
    rw [he] at eq
    exact eq
  refine ⟨ho, ?_⟩
  intro o
  obtain ⟨A, rfl⟩ := orbit_surjective n o
  obtain ⟨z, hz, hr⟩ := ho A
  exact ⟨z, congrArg orbit hz, by rw [descend_apply _ (r.perm n), hr]⟩

theorem everyCopy (one : OneCopy.{w}) (r : Reader H) (J : Copy H.π) : Realizes r J := by
  obtain ⟨_, sub, a, _⟩ := orderedTransfer one r J (fun i : Empty => i.elim)
  exact allColors sub a

/-- §3.3.1, ZFC consumer only. The fixed reader is chosen before the copies
and tests. The two independent inputs are explicit parameters. -/
theorem universal_zfc (one : OneCopy.{w}) (r : Reader H) (hostCopy : Copy H.π) :
    (∀ n, 0 < n → Function.Surjective (r.read n) ∧
      Function.Surjective (descend (r.read n)) ∧
      (∀ A, MeasurableSet (fiber H.π (r.read n) A)) ∧
      (∀ o, MeasurableSet (fiber H.π (fun z : Fin n ↪ Y =>
        descend (r.read n) (Set.powersetCard.ofFinEmb n Y z)) o)) ∧
      (∀ σ z, r.read n (reindex σ z) = σ • r.read n z)) ∧
    (∀ J : Copy H.π, Realizes r J) ∧
    ∀ (J : Copy H.π) {I D : Type*} [Countable I] [Countable D]
        (c : I → Test.{_,_,w} H.π) (u : D → UTest.{_,_,w} H.π),
      ∃ K : Copy H.π, Further J K ∧ Aligned r K ∧ Realizes r J ∧ Factors r K c u := by
  refine ⟨?_, everyCopy one r, ?_⟩
  · intro n hn
    obtain ⟨ho, hu⟩ := everyCopy one r hostCopy n hn
    refine ⟨?_, ?_, r.borel n, descend_borel _ (r.perm n) (r.borel n), r.perm n⟩
    · intro A
      obtain ⟨z, _, h⟩ := ho A
      exact ⟨z.trans hostCopy.emb, h⟩
    · intro o
      obtain ⟨z, _, h⟩ := hu o
      exact ⟨_, h⟩
  · intro J I D _ _ c u
    obtain ⟨K, sub, a, hf⟩ := simultaneous one r J c u
    exact ⟨K, sub, a, allColors sub a, hf⟩

end

end InvariantsUniversality.Universal
