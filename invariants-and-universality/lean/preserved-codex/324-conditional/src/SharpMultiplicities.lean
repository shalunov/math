import CanonicalEquivalences
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic

/-! Corollary 3.2.4, ce:thm:rainbow. Ordinary carriers.
Manuscript 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, Canonical-Equivalences.tex:314–353.
CE donor 21b297b0a1a54ae3f0ae92c1385e09e73a115425, blob 6e63b0f42bc9afddbffbb2aefaf56f009c59eca5.
No internal determinacy interpretation is claimed. -/

set_option autoImplicit false
open Set Function CE
namespace IU324
noncomputable section
universe v
variable {n : ℕ} {α : Type} {Y : Type v} {Tag : Type}

/-- Actual unordered n-element subsets, without a chosen ordering. -/
def HasSize (n : ℕ) (U : Set α) : Prop :=
  ∃ s : Fin n → α, Injective s ∧ range s = U

abbrev NSet (α : Type) (n : ℕ) := {U : Set α // HasSize n U}

def pack (s : Fin n → α) (hs : Injective s) : NSet α n :=
  ⟨range s, s, hs, rfl⟩

theorem HasSize.finite {U : Set α} (h : HasSize n U) : U.Finite := by
  obtain ⟨s, _, rfl⟩ := h
  exact finite_range s

theorem HasSize.image {U : Set α} (h : HasSize n U) {β : Type} (f : α → β)
    (hf : InjOn f U) : HasSize n (f '' U) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨f ∘ s, fun i j e => hs (hf (mem_range_self i) (mem_range_self j) e), (range_comp f s)⟩

def CountableFibers (f : NSet Large n → Y) : Prop := ∀ y, Set.Countable {u | f u = y}

def Fiber (f : NSet Large n → Y) (U : Set Large) (y : Y) : Set (NSet Large n) :=
  {u | u.val ⊆ U ∧ f u = y}

/-- Countably many unordered inputs cannot accommodate an injection
of Cantor many ordered presentations, even with arbitrary permutations. -/
theorem countable_presentations {f : NSet Large n → Y} (hc : CountableFibers f)
    (y : Y) (x : C → Fin n → Large) (hx : ∀ z, Injective (x z))
    (hy : ∀ z, f (pack (x z) (hx z)) = y) (hi : Injective x) : False := by
  let B := ⋃ u ∈ {u | f u = y}, u.val
  have hb : B.Countable := (hc y).biUnion (fun u _ => u.property.finite.countable)
  let : Countable B := hb.to_subtype
  let F : C → (Fin n → B) := fun z i => ⟨x z i, mem_iUnion₂.mpr
    ⟨pack (x z) (hx z), hy z, mem_range_self i⟩⟩
  have hf : Injective F := by
    intro z w e
    exact hi (funext fun i => congrArg Subtype.val (congrFun e i))
  classical
  let : Countable C := hf.countable
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat C
  apply cantor_injective (fun A : Set ℕ => k (fun i => decide (i ∈ A)))
  intro A D e
  ext i
  simpa using congrFun (hk e) i

variable {A B : Shape Tag}

/-- Each closed column is permanently occupied infinitely often.
A separate stream for each bit varies two columns in the kernel. -/
theorem variations (M : Obj A) (a b : A.E) (hab : a ≠ b) (he : M.q a = M.q b) :
    ∃ Xs : C → CE.X A, Injective Xs ∧
      (∀ z d, Set.Infinite {r | (Xs z).col r = d}) ∧
      ∀ z w, M.q ∘ (Xs z).col = M.q ∘ (Xs w).col := by
  classical
  obtain ⟨p, hp, hfull⟩ := streams (Sum.inl (⊥ : A.E) : A.E ⊕ ℕ)
  let g : C → A.E ⊕ ℕ → A.E := fun z => Sum.elim id (fun i => if z i then a else b)
  have pools (z : C) (d : A.E) : Set.Infinite {r | g z (p r) = d} := by
    apply (hfull (Sum.inl d)).mono
    intro r hr
    exact congrArg (g z) (show p r = Sum.inl d from hr)
  let Xs : C → CE.X A := fun z => {
    col := g z ∘ p
    countable := hp.mono (fun r hr eq => hr (congrArg (g z) (show p r = Sum.inl ⊥ from eq)))
    generated := by
      intro P _ _ _ h d
      obtain ⟨r, hr⟩ := (pools z d).nonempty
      exact (show g z (p r) = d from hr) ▸ (show P (g z (p r)) from h r) }
  refine ⟨Xs, ?_, pools, ?_⟩
  · intro z w e
    funext i
    obtain ⟨r, hr⟩ := (hfull (Sum.inr i)).nonempty
    have k : g z (p r) = g w (p r) := congrArg (fun t : CE.X A => t.col r) e
    rw [show p r = Sum.inr i from hr] at k
    cases hz : z i <;> cases hw : w i <;> simp [g, hz, hw, hab, Ne.symm hab] at k ⊢
  · intro z w
    funext r
    change M.q (g z (p r)) = M.q (g w (p r))
    cases p r with
    | inl => rfl
    | inr i => cases hz : z i <;> cases hw : w i <;> simp [g, hz, hw, he]


theorem rows_determine {x y : CE.X A} (h : x.sm = y.sm) : x = y := by
  have hc : x.col = y.col := by
    funext r
    apply Subtype.ext
    ext i
    change r ∈ (x.sm i).val ↔ r ∈ (y.sm i).val
    rw [h]
  cases x
  cases y
  congr

theorem match_rows (G : System Tag) (x y : CE.X A)
    (h : (G.M A).q ∘ x.col = (G.M A).q ∘ y.col) :
    G.matchOn (input A.tag x.sm) (input A.tag y.sm) := by
  have tag (v : CE.X A) : tagged A.tag v.row = A := by
    cases A
    unfold tagged
    congr 1
    exact v.shape_eq
  apply (same_shapes G x y _ _ (tag x).symm (tag y).symm (HEq.rfl)).mp
  exact ⟨Obj.Iso.id _, G.id _, h.symm⟩

/-- The diagonal part of the actual same-copy comparison on distinct tuples. -/
def Compares (G : System Tag) (t : Tag) (e : Small → Large)
    (f : NSet Large n → Y) : Prop :=
  ∀ (s v : Fin n → Small) (hs : Injective (e ∘ s)) (hv : Injective (e ∘ v)),
    f (pack (e ∘ s) hs) = f (pack (e ∘ v) hv) ↔ G.matchOn (input t s) (input t v)

theorem faithful {G : System Tag} {t : Tag} {e : Small → Large}
    {f : NSet Large n → Y} (he : Injective e) (hc : CountableFibers f)
    (h : Compares G t e f) (s : Fin n → Small) (hs : Injective s) :
    Injective (G.M (tagged t (fun i => (s i).val))).q := by
  let A := tagged t (fun i => (s i).val)
  intro a b eq
  by_contra ne
  obtain ⟨Xs, hi, _, same⟩ := variations (G.M A) a b ne eq
  have hx (z) : Injective (e ∘ (Xs z).sm) := by
    apply he.comp
    intro i j h'
    apply hs
    apply (coincidence s i j).mpr
    have heq : sh (Xs z).sm = sh s := (Xs z).shape_eq
    rw [← heq]
    exact (coincidence _ i j).mp h'
  let z₀ : C := fun _ => false
  apply countable_presentations hc (f (pack _ (hx z₀))) (fun z => e ∘ (Xs z).sm) hx
  · intro z
    exact (h _ _ (hx z) (hx z₀)).mpr (match_rows G _ _ (same z z₀))
  · intro z w k
    exact hi (rows_determine (funext fun i => he (congrFun k i)))


/-- Nonempty subfamilies only. A member may itself be the empty set. -/
def cl (U : Set (Set C)) : Set (Set C) :=
  {z | ∃ D ⊆ U, D.Nonempty ∧ ⋂₀ D = z}

theorem cl_range {ι : Type} (s : ι → Set C) (z : Set C) :
    z ∈ cl (range s) ↔ ∃ D : Set ι, D.Nonempty ∧ ∀ r, r ∈ z ↔ D ⊆ {i | r ∈ s i} := by
  constructor
  · rintro ⟨U, hu, ⟨x, hx⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hu hx
    refine ⟨s ⁻¹' U, ⟨i, hx⟩, fun r => ⟨fun h j hj => mem_sInter.mp h _ hj, ?_⟩⟩
    intro h
    apply mem_sInter.mpr
    intro y hy
    obtain ⟨j, rfl⟩ := hu hy
    exact h hy
  · rintro ⟨D, hd, h⟩
    refine ⟨s '' D, image_subset_range _ _, hd.image _, Set.ext fun r => ?_⟩
    rw [h, mem_sInter]
    exact ⟨fun k i hi => k _ (mem_image_of_mem s hi),
      by rintro k _ ⟨i, hi, rfl⟩; exact k hi⟩

theorem closed_meet (A : Shape Tag) (D : Set (Fin A.arity)) :
    ∃ d : A.E, D ⊆ d.val ∧ ∀ a : A.E, D ⊆ a.val → d.val ⊆ a.val := by
  let T := {a : A.E | D ⊆ a.val}
  have h : ∃ d : A.E, D ⊆ d.val ∧ ∀ a ∈ T, d.val ⊆ a.val := by
    refine Set.Finite.induction_on_subset
      (motive := fun U _ => ∃ d : A.E, D ⊆ d.val ∧ ∀ a ∈ U, d.val ⊆ a.val)
      T (Set.toFinite T) ?_ ?_
    · exact ⟨⊤, subset_univ _, fun _ h => False.elim h⟩
    · intro a U ha _ _ ih
      obtain ⟨d, hd, hh⟩ := ih
      refine ⟨a ⊓ d, subset_inter ha hd, ?_⟩
      intro b hb
      rcases mem_insert_iff.mp hb with rfl | h'
      · exact inter_subset_left
      · exact inter_subset_right.trans (hh b h')
  exact h

theorem faithful_filter (M : Obj A) (h : Injective M.q) (d a : A.E) :
    M.q d ⊓ M.q a = M.q d ↔ d.val ⊆ a.val := by
  rw [← M.map_inf, h.eq_iff]
  exact ⟨fun e => (congrArg Subtype.val e) ▸
    (show (d ⊓ a).val ⊆ a.val from inter_subset_right),
    fun e => Subtype.ext (Set.inter_eq_self_of_subset_left e)⟩

theorem proper_filters (M : Obj A) (h : Injective M.q) (x : CE.X A) (z : Set C) :
    z ∈ cl (range x.row) ↔
      ∃ d : M.Q, d ≠ ⊥ ∧ ∀ r, r ∈ z ↔ d ⊓ M.q (x.col r) = d := by
  rw [cl_range]
  constructor
  · rintro ⟨D, ⟨i, hi⟩, hD⟩
    obtain ⟨d, sub, hd⟩ := closed_meet A D
    refine ⟨M.q d, ?_, fun r => (hD r).trans ?_⟩
    · rw [← M.map_bot, Ne, h.eq_iff]
      intro e
      have k := sub hi
      rw [e] at k
      exact k
    · rw [faithful_filter M h]
      exact ⟨hd _, fun k => sub.trans k⟩
  · rintro ⟨v, hv, he⟩
    obtain ⟨d, rfl⟩ := M.onto v
    have hn : d.val.Nonempty := by
      by_contra hd
      exact hv ((congrArg M.q (show d = ⊥ from Subtype.ext
        (Set.not_nonempty_iff_eq_empty.mp hd))).trans M.map_bot)
    exact ⟨d.val, hn, fun r => (he r).trans (faithful_filter M h d (x.col r))⟩

theorem transport_filter {M : Obj A} {N : Obj B}
    (x : CE.X A) (y : CE.X B) (hx : Injective M.q) (hy : Injective N.q)
    (σ : M.Iso N) (eq : N.q ∘ y.col = σ.e ∘ M.q ∘ x.col) :
    cl (range x.row) = cl (range y.row) := by
  ext z
  rw [proper_filters M hx, proper_filters N hy]
  have step (d : M.Q) (r : C) :
      d ⊓ M.q (x.col r) = d ↔ σ.e d ⊓ N.q (y.col r) = σ.e d := by
    rw [show N.q (y.col r) = σ.e (M.q (x.col r)) from congrFun eq r,
      ← σ.meet, σ.e.injective.eq_iff]
  constructor
  · rintro ⟨d, hd, k⟩
    exact ⟨σ.e d, fun h => hd (σ.e.injective (h.trans σ.bot.symm)),
      fun r => (k r).trans (step d r)⟩
  · rintro ⟨v, hv, k⟩
    obtain ⟨d, rfl⟩ := σ.e.surjective v
    exact ⟨d, fun h => hv ((congrArg σ.e h).trans σ.bot), fun r => (k r).trans (step d r).symm⟩

theorem same_family {G : System Tag} {t : Tag} {e : Small → Large}
    {f : NSet Large n → Y} (he : Injective e) (hc : CountableFibers f)
    (h : Compares G t e f) (s v : Fin n → Small) (hs : Injective (e ∘ s))
    (hv : Injective (e ∘ v)) (eq : f (pack _ hs) = f (pack _ hv)) :
    cl (range (fun i => (s i).val)) = cl (range (fun i => (v i).val)) := by
  obtain ⟨σ, _, k⟩ := (h s v hs hv).mp eq
  exact transport_filter (input t s) (input t v)
    (faithful he hc h s (Injective.of_comp hs)) (faithful he hc h v (Injective.of_comp hv)) σ k


/-- On valid inputs the only regularity is the Borel equality test.
Different tags can have different answer types. -/
def GoodEq (f : NSet Large n → Y) (z : Fin n ⊕ Fin n → Large) : Prop :=
  ∃ (hs : Injective (z ∘ Sum.inl)) (ht : Injective (z ∘ Sum.inr)),
    f (pack _ hs) = f (pack _ ht)

def Regular (f : NSet Large n → Y) : Prop := BorelTest (GoodEq f)

theorem inj_of_shape {ι κ : Type} {s v : ι → Large}
    (h : sh (forget ∘ s) = sh (forget ∘ v)) (j : κ → ι) :
    Injective (s ∘ j) ↔ Injective (v ∘ j) := by
  have same (i k : ι) : s i = s k ↔ v i = v k := by
    have hi : Injective forget := fun _ _ e => Subtype.ext (congrArg (fun a : Small => a.val) e)
    rw [← hi.eq_iff, ← hi.eq_iff (a := v i) (b := v k)]
    change (forget ∘ s) i = (forget ∘ s) k ↔ (forget ∘ v) i = (forget ∘ v) k
    rw [coincidence, coincidence (forget ∘ v), h]
  exact ⟨fun hs i k e => hs ((same _ _).mpr e), fun hv i k e => hv ((same _ _).mp e)⟩

open scoped Classical

def total (f : NSet Large n → Y) (s : Fin n → Large) : Option Y :=
  if h : Injective s then some (f (pack s h)) else none

theorem regular_total (f : NSet Large n → Y) (hf : Regular f) :
    BorelTest (fun z : Fin n ⊕ Fin n → Large =>
      total f (z ∘ Sum.inl) = total f (z ∘ Sum.inr)) := by
  let bad := fun z : Fin n ⊕ Fin n → Large =>
    ¬ Injective (z ∘ Sum.inl) ∧ ¬ Injective (z ∘ Sum.inr)
  have hb : BorelTest bad := borel_of_shape bad (fun _ _ h =>
    and_congr (not_congr (inj_of_shape h _)) (not_congr (inj_of_shape h _)))
  obtain ⟨W, hw, kw⟩ := hf
  obtain ⟨V, hv, kv⟩ := hb
  refine ⟨W ∪ V, hw.union hv, ?_⟩
  intro z s h
  rw [mem_union, kw z s h, kv z s h]
  by_cases hs : Injective (s ∘ Sum.inl) <;> by_cases ht : Injective (s ∘ Sum.inr) <;>
    simp [GoodEq, total, bad, hs, ht]

variable {k : Tag → ℕ} {Out : Tag → Type v}

def taggedColors (f : ∀ i, NSet Large (k i) → Out i) :
    Family k (Σ i, Option (Out i)) := fun i s => ⟨i, total (f i) s⟩

theorem taggedBorel {f : ∀ i, NSet Large (k i) → Out i} (hf : ∀ i, Regular (f i)) :
    BorelMixed (taggedColors f) := by
  intro i j
  by_cases h : i = j
  · subst j
    unfold eqTest taggedColors
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      using regular_total (f i) (hf i)
  · refine ⟨∅, @MeasurableSet.empty _ (borel _), fun z s _ => iff_of_false (notMem_empty z) ?_⟩
    exact fun e => h (congrArg Sigma.fst e)

theorem family_comparison [Countable Tag] (up : ColorCopy)
    {f : ∀ i, NSet Large (k i) → Out i} (hf : ∀ i, Regular (f i)) :
    ∃ e, IsCopy e ∧ ∃ G : System Tag, ∀ i, Compares G i e (f i) := by
  obtain ⟨e, he, G, h⟩ := eqcanon_of_colorCopy up (taggedBorel hf)
  refine ⟨e, he, G, ?_⟩
  intro i s v hs hv
  simpa [taggedColors, total, hs, hv] using h i i s v

/-- Intersection equality is determined on the joint closed shape. -/
theorem subtest {ι : Type} (s : ι → Large) {d b : Set ι} (hd : d.Nonempty) (hb : b.Nonempty) :
    (∀ r, d ⊆ {i | r ∈ (s i).val} ↔ b ⊆ {i | r ∈ (s i).val}) ↔
    ∀ a ∈ sh (forget ∘ s), d ⊆ a ↔ b ⊆ a := by
  constructor
  · intro h a ha
    exact ha {u | d ⊆ u ↔ b ⊆ u} (iff_of_false (fun e => hd.ne_empty (eq_empty_of_subset_empty e))
      (fun e => hb.ne_empty (eq_empty_of_subset_empty e))) (iff_of_true (subset_univ _) (subset_univ _))
      (fun a b x y => by
        change (_ ⊆ a ∩ b ↔ _ ⊆ a ∩ b)
        rw [subset_inter_iff, subset_inter_iff]
        exact and_congr x y) h
  · exact fun h r => h _ (fun _ _ _ _ hc => hc r)


def witness (U : NSet Large n) : Set (Set C) := cl (Subtype.val '' U.val)

theorem cl_subfamily {ι : Type} (s : ι → Large) {j : Fin n → ι}
    (hs : Injective (s ∘ j)) (z : Set C) :
    z ∈ witness (pack _ hs) ↔ ∃ d : Set (Fin n), d.Nonempty ∧
      ∀ r, r ∈ z ↔ j '' d ⊆ {i | r ∈ (s i).val} := by
  unfold witness pack
  rw [← range_comp, cl_range]
  simp only [image_subset_iff]
  rfl

theorem cl_subset_shape {ι : Type} (s : ι → Large) {j k' : Fin n → ι}
    (hs : Injective (s ∘ j)) (ht : Injective (s ∘ k')) :
    witness (pack _ hs) ⊆ witness (pack _ ht) ↔
      ∀ d : Set (Fin n), d.Nonempty → ∃ b : Set (Fin n), b.Nonempty ∧
        ∀ a ∈ sh (forget ∘ s), j '' d ⊆ a ↔ k' '' b ⊆ a := by
  constructor
  · intro h d hd
    let z := {r | j '' d ⊆ {i | r ∈ (s i).val}}
    have hz : z ∈ witness (pack _ hs) :=
      (cl_subfamily s hs z).mpr ⟨d, hd, fun _ => Iff.rfl⟩
    obtain ⟨b, hb, he⟩ := (cl_subfamily s ht z).mp (h hz)
    exact ⟨b, hb, (subtest s (hd.image _) (hb.image _)).mp he⟩
  · intro h z hz
    obtain ⟨d, hd, he⟩ := (cl_subfamily s hs z).mp hz
    obtain ⟨b, hb, h'⟩ := h d hd
    refine (cl_subfamily s ht z).mpr ⟨b, hb, fun r => (he r).trans ?_⟩
    exact (subtest s (hd.image _) (hb.image _)).mpr h' r

theorem witness_regular (n : ℕ) : Regular (witness (n := n)) := by
  apply borel_of_shape
  have step (s v : Fin n ⊕ Fin n → Large) (h : sh (forget ∘ s) = sh (forget ∘ v)) :
      GoodEq witness s → GoodEq witness v := by
    rintro ⟨hs, ht, he⟩
    refine ⟨(inj_of_shape h _).mp hs, (inj_of_shape h _).mp ht, ?_⟩
    rw [Set.Subset.antisymm_iff, cl_subset_shape, cl_subset_shape, ← h]
    exact ⟨(cl_subset_shape s hs ht).mp he.subset, (cl_subset_shape s ht hs).mp he.symm.subset⟩
  exact fun s t h => ⟨step s t h, step t s h.symm⟩

theorem self_cl (U : Set (Set C)) : U ⊆ cl U := by
  intro z hz
  exact ⟨{z}, singleton_subset_iff.mpr hz, singleton_nonempty _, sInter_singleton _⟩

theorem finite_cl {U : Set (Set C)} (h : U.Finite) : (cl U).Finite := by
  apply (h.powerset.image (fun d => ⋂₀ d)).subset
  rintro _ ⟨D, hd, _, rfl⟩
  exact ⟨D, hd, rfl⟩

theorem witness_finite (n : ℕ) (Z : Set (Set C)) :
    Set.Finite {u : NSet Large n | witness u = Z} := by
  by_cases h : ∃ u : NSet Large n, witness u = Z
  · obtain ⟨u, rfl⟩ := h
    have hz := finite_cl (u.property.finite.image Subtype.val)
    have hf := hz.preimage (f := (Subtype.val : Large → Set C)) Subtype.val_injective.injOn
    apply (hf.powerset.preimage (f := (Subtype.val : NSet Large n → Set Large))
      Subtype.val_injective.injOn).subset
    intro v hv x hx
    change x.val ∈ witness u
    rw [← show witness v = witness u from hv]
    exact self_cl _ (mem_image_of_mem _ hx)
  · exact Set.finite_empty.subset fun u hu => (h ⟨u, hu⟩).elim

theorem witness_countable (n : ℕ) : CountableFibers (witness (n := n)) :=
  fun Z => (witness_finite n Z).countable


/-- Interface to the finite calculation. The carrier is a finite family of
sets of points. No copy or coloring occurs in either count input. -/
abbrev Generators (n : ℕ) (Z : Set (Set C)) :=
  {U : Set (Set C) // HasSize n U ∧ cl U = Z}

def term (n j : ℕ) : ℕ := Nat.choose (2 ^ j - 1 - j) (n - j)
def R (n : ℕ) : ℕ := (Finset.Icc 1 n).sup (term n)

def CountBound : Prop := ∀ n : ℕ, 0 < n → ∀ Z : Set (Set C), Z.Finite →
  Nonempty (Generators n Z ↪ Fin (R n))

def AllCells {j : ℕ} (s : Fin j → Set C) : Prop :=
  ∀ D : Set (Fin j), Set.Infinite {r | {i | r ∈ s i} = D}

def CountExtremal : Prop := ∀ (n j : ℕ), 1 ≤ j → j ≤ n →
  ∀ s : Fin j → Set C, (∀ i, (s i).Countable) → AllCells s →
    Nonempty (Fin (term n j) ↪ Generators n (cl (range s)))

def InitialValues : Prop :=
  [R 1, R 2, R 3, R 4, R 5, R 6] = [1, 1, 1, 4, 11, 55]

def Bounded (f : NSet Large n → Y) (U : Set Large) (b : ℕ) : Prop :=
  ∀ y : Y, Nonempty (↥(Fiber f U y) ↪ Fin b)

theorem global_bound (bound : CountBound) (hn : 0 < n) :
    Bounded (witness (n := n)) univ (R n) := by
  intro Z
  by_cases h : (Fiber (witness (n := n)) univ Z).Nonempty
  · obtain ⟨u, _, rfl⟩ := h
    obtain ⟨b⟩ := bound n hn (witness u) (finite_cl (u.property.finite.image _))
    let g : ↥(Fiber (witness (n := n)) univ (witness u)) → Generators n (witness u) :=
      fun v => ⟨Subtype.val '' v.val.val, v.val.property.image _ Subtype.val_injective.injOn,
        v.property.2⟩
    have hi : Injective g := by
      intro v w eq
      exact Subtype.ext (Subtype.ext (Set.image_injective.mpr Subtype.val_injective
        (congrArg (fun z : Generators n (witness u) => z.val) eq)))
    exact ⟨(Embedding.mk g hi).trans b⟩
  · exact ⟨⟨fun u => (h ⟨u.val, u.property⟩).elim, fun u => (h ⟨u.val, u.property⟩).elim⟩⟩

theorem present {e : Small → Large} {S : NSet Large n}
    (h : S.val ⊆ range e) :
    ∃ s : Fin n → Small, Injective (e ∘ s) ∧ range (e ∘ s) = S.val := by
  obtain ⟨x, hx, ex⟩ := S.property
  have pre (i : Fin n) : ∃ s, e s = x i := h (ex ▸ mem_range_self i)
  choose s hs using pre
  refine ⟨s, ?_⟩
  rw [show e ∘ s = x from funext hs]
  exact ⟨hx, ex⟩

/-- The map on each actual copy fiber takes values in one family of
unordered generators. It is independent of the chosen tuple order. -/
theorem upper_one {G : System Tag} {t : Tag} {e : Small → Large}
    {f : NSet Large n → Y} (he : Injective e) (hc : CountableFibers f)
    (h : Compares G t e f) (bound : CountBound) (hn : 0 < n) :
    Bounded f (range e) (R n) := by
  intro y
  let F := Fiber f (range e) y
  by_cases ne : F.Nonempty
  · let u : ↥F := ⟨ne.choose, ne.choose_spec⟩
    choose s hs ex using (fun v : ↥F => present (e := e) (S := v.val) v.property.1)
    let U (v : ↥F) := range (fun i => (s v i).val)
    have key (v : ↥F) : pack _ (hs v) = v.val := Subtype.ext (ex v)
    have hu (v : ↥F) : HasSize n (U v) := by
      exact ⟨_, fun i j eq => hs v (congrArg e (Subtype.ext eq)), rfl⟩
    have closed (v : ↥F) : cl (U v) = cl (U u) := by
      apply same_family he hc h (s v) (s u) (hs v) (hs u)
      rw [key, key]
      exact v.property.2.trans u.property.2.symm
    let g : ↥F → Generators n (cl (U u)) := fun v => ⟨U v, hu v, closed v⟩
    have hi : Injective g := by
      intro v w eq
      have hvw : U v = U w := congrArg (fun z : Generators n (cl (U u)) => z.val) eq
      have ks : range (s v) = range (s w) := by
        apply Set.image_injective.mpr (Subtype.val_injective (p := fun a : Set C => a.Countable))
        rw [← range_comp, ← range_comp]
        exact hvw
      apply Subtype.ext
      apply Subtype.ext
      rw [← ex, ← ex, range_comp, range_comp, ks]
    obtain ⟨b⟩ := bound n hn _ (finite_cl (hu u).finite)
    exact ⟨(Embedding.mk g hi).trans b⟩
  · exact ⟨⟨fun u => (ne ⟨u.val, u.property⟩).elim, fun u => (ne ⟨u.val, u.property⟩).elim⟩⟩

theorem simultaneous_upper [Countable Tag] (up : ColorCopy) (bound : CountBound)
    {f : ∀ i, NSet Large (k i) → Out i} (pos : ∀ i, 0 < k i)
    (hf : ∀ i, Regular (f i)) (hc : ∀ i, CountableFibers (f i)) :
    ∃ e, IsCopy e ∧ ∀ i, Bounded (f i) (range e) (R (k i)) := by
  obtain ⟨e, he, _, h⟩ := family_comparison up hf
  exact ⟨e, he, fun i => upper_one he.1 (hc i) (h i) bound (pos i)⟩


/-- Borel lift on enumerations of countably infinite sets, requiring
correctness only on valid presentations in the original domain. -/
def ListLift (h : Large → Small) : Prop :=
  ∃ L : Padding.Stream → Padding.Stream, @Measurable _ _ (borel _) (borel _) L ∧
    ∀ z (S : Large), Padding.unpack z = S.val → Padding.unpack (L z) = (h S).val

def Subcopy (a : Large → Large) : Prop := Injective a ∧ ListLift (forget ∘ a)

/-- The unary specialization of ce:eq:free, with disjoint blocks.
This is a prior-theorem input, with no intersection preservation assumed. -/
def Blocks (h : Large → Small) (d : Small → Large) : Prop :=
  ∃ P : Finset C → Set C, (∀ F G w, w ∈ P F → w ∈ P G → F = G) ∧
    ∀ (S : Small) (w : C), w ∈ (h (d S)).val ↔
      ∃ F : Finset C, (F : Set C) ⊆ S.val ∧ w ∈ P F

def UnaryFree : Prop := ∀ h : Large → Small, ListLift h →
  ∃ d, IsCopy d ∧ Blocks h d

def meet (S T : Small) : Small := ⟨S.val ∩ T.val, S.property.mono inter_subset_left⟩

def Binary (d : Small → Large) : Prop :=
  ∀ S T, (d (meet S T)).val = (d S).val ∩ (d T).val

/-- The local parameterization preserves meets since the incidence
equation between the three rows survives closing the columns. -/
theorem binary_local {d : Small → Large} (hd : Preserves d) : Binary d := by
  intro S T
  let u : Option Bool → Small
    | none => meet S T
    | some true => S
    | some false => T
  let P := {p : Set (Option Bool) | none ∈ p ↔ some true ∈ p ∧ some false ∈ p}
  have hp : sh u ⊆ P := by
    intro a ha
    refine ha P (by simp [P]) (by simp [P]) ?_ (fun _ => Iff.rfl)
    intro a b ha hb
    change none ∈ a ↔ _ at ha
    change none ∈ b ↔ _ at hb
    change (none ∈ a ∧ none ∈ b) ↔
      (some true ∈ a ∧ some true ∈ b) ∧ (some false ∈ a ∧ some false ∈ b)
    rw [ha, hb]
    exact and_and_and_comm
  rw [← hd _ u] at hp
  ext w
  exact hp (show {i | w ∈ (d (u i)).val} ∈ sh (forget ∘ d ∘ u) from
    fun _ _ _ _ hc => hc w)

/-- For the output, use the same support on the two inputs. -/
theorem binary_output {a : Large → Large} {d : Small → Large}
    (hb : Blocks (forget ∘ a) d) : Binary (a ∘ d) := by
  obtain ⟨P, unique, mem⟩ := hb
  intro S T
  ext w
  change w ∈ ((forget ∘ a) (d (meet S T))).val ↔
    w ∈ ((forget ∘ a) (d S)).val ∧ w ∈ ((forget ∘ a) (d T)).val
  rw [mem, mem, mem]
  constructor
  · rintro ⟨F, hs, hw⟩
    exact ⟨⟨F, hs.trans inter_subset_left, hw⟩, ⟨F, hs.trans inter_subset_right, hw⟩⟩
  · rintro ⟨⟨F, hs, hw⟩, ⟨G, ht, hv⟩⟩
    obtain rfl := unique F G w hw hv
    exact ⟨F, subset_inter hs ht, hw⟩

def narrow (s : Set C) : Small :=
  if h : s.Countable then ⟨s, h⟩ else ⟨∅, countable_empty⟩

theorem narrow_val {s : Set C} (h : s.Countable) : (narrow s).val = s := by
  rw [narrow, dite_eq_left h]

def reads (d : Small → Large) (s : Set C) : Set C := (d (narrow s)).val

def Meets (d : Small → Large) : Prop :=
  ∀ D : Set (Set C), D.Finite → D.Nonempty → (∀ x ∈ D, x.Countable) →
    reads d (⋂₀ D) = ⋂₀ (reads d '' D)

theorem count_inter {D : Set (Set C)} (ne : D.Nonempty) (hc : ∀ x ∈ D, x.Countable) :
    (⋂₀ D).Countable := by
  obtain ⟨x, hx⟩ := ne
  exact (hc x hx).mono (sInter_subset_of_mem hx)

theorem all_meets {d : Small → Large} (h : Binary d) : Meets d := by
  intro D hf
  induction D, hf using Set.Finite.induction_on with
  | empty => exact fun ne => (ne.ne_empty rfl).elim
  | @insert x D _ _ ih =>
    intro ne hc
    have hx := hc x (mem_insert x D)
    by_cases hD : D.Nonempty
    · have hh : ∀ y ∈ D, y.Countable := fun y hy => hc y (mem_insert_of_mem _ hy)
      have ht := count_inter hD hh
      have hs : narrow (x ∩ ⋂₀ D) = meet (narrow x) (narrow (⋂₀ D)) := by
        apply Subtype.ext
        rw [narrow_val (hx.mono inter_subset_left)]
        exact congrArg₂ (· ∩ ·) (narrow_val hx).symm (narrow_val ht).symm
      rw [image_insert_eq, sInter_insert, sInter_insert, ← ih hD hh]
      unfold reads
      rw [hs, h]
    · rw [not_nonempty_iff_eq_empty.mp hD, insert_empty_eq, sInter_singleton,
        image_singleton, sInter_singleton]

/-- The prescribed subcopy need not preserve shapes. -/
theorem thin_subcopy (up : UnaryFree) {a : Large → Large} (ha : Subcopy a) :
    ∃ d, IsCopy d ∧ Meets d ∧ Meets (a ∘ d) ∧ Binary (a ∘ d) := by
  obtain ⟨d, hd, hb⟩ := up (forget ∘ a) ha.2
  exact ⟨d, hd, all_meets (binary_local hd.2.1), all_meets (binary_output hb), binary_output hb⟩


/-- The full Venn configuration is realized in the parameter space.
Every cell, including the empty column, has infinitely many points. -/
theorem venn (j : ℕ) :
    ∃ s : Fin j → Set C, (∀ i, (s i).Countable) ∧ AllCells s := by
  obtain ⟨p, hp, hs⟩ := streams (∅ : Set (Fin j))
  refine ⟨fun i => {r | i ∈ p r}, ?_, hs⟩
  intro i
  apply hp.mono
  intro r h
  exact (show (p r).Nonempty from ⟨i, h⟩).ne_empty

theorem small_cl {U : Set (Set C)} (hc : ∀ x ∈ U, x.Countable) :
    ∀ z ∈ cl U, z.Countable := by
  rintro _ ⟨D, hd, hn, rfl⟩
  exact count_inter hn (fun x hx => hc x (hd hx))

theorem map_cl {d : Small → Large} (h : Meets d) {U : Set (Set C)}
    (hf : U.Finite) (hc : ∀ x ∈ U, x.Countable) :
    cl (reads d '' U) = reads d '' cl U := by
  ext z
  constructor
  · rintro ⟨V, hv, ne, rfl⟩
    obtain ⟨D, hd, rfl⟩ := subset_image_iff.mp hv
    have hn := ne.of_image
    exact ⟨⋂₀ D, ⟨D, hd, hn, rfl⟩, h D (hf.subset hd) hn (fun x hx => hc x (hd hx))⟩
  · rintro ⟨_, ⟨D, hd, hn, rfl⟩, rfl⟩
    exact ⟨_, image_mono hd, hn.image _, (h D (hf.subset hd) hn (fun x hx => hc x (hd hx))).symm⟩

/-- All choices of generators survive in one fiber of the original
coloring on the prescribed copy. The parameters are countable sets. -/
theorem transport_generators {Z : Set (Set C)} (hc : ∀ x ∈ Z, x.Countable)
    {a : Large → Large} {d : Small → Large} (ha : Injective a) (hd : Injective d)
    (hm : Meets (a ∘ d)) :
    Nonempty (Generators n Z ↪ ↥(Fiber (witness (n := n)) (range a) (reads (a ∘ d) '' Z))) := by
  let F := (a ∘ d) ∘ narrow
  have inj : InjOn F Z := by
    intro x hx y hy h
    have eq := (ha.comp hd) (show a (d (narrow x)) = a (d (narrow y)) from h)
    exact (narrow_val (hc x hx)).symm.trans ((congrArg Subtype.val eq).trans (narrow_val (hc y hy)))
  have sub (U : Generators n Z) : U.val ⊆ Z :=
    (self_cl U.val).trans U.property.2.subset
  let g : Generators n Z → NSet Large n :=
    fun U => ⟨F '' U.val, U.property.1.image F (inj.mono (sub U))⟩
  have gi : Injective g := by
    intro U V e
    apply Subtype.ext
    exact (inj.image_eq_image_iff (sub U) (sub V)).mp (congrArg Subtype.val e)
  have ok (U : Generators n Z) :
      g U ∈ Fiber witness (range a) (reads (a ∘ d) '' Z) := by
    constructor
    · rintro _ ⟨x, _, rfl⟩
      exact ⟨d (narrow x), rfl⟩
    · change cl (Subtype.val '' (F '' U.val)) = _
      rw [image_image]
      exact (map_cl hm U.property.1.finite (fun x hx => hc x (sub U hx))).trans
        (congrArg (Set.image (reads (a ∘ d))) U.property.2)
  exact ⟨⟨fun U => ⟨g U, ok U⟩, fun _ _ e => gi (congrArg Subtype.val e)⟩⟩

/-- Points distinguishing the singleton from the empty set reproduce
the original incidence in every row, including unoccupied coordinates. -/
theorem copy_points {d : Small → Large} (hi : Injective d) (h : Binary d) :
    ∃ p : C → C, Injective p ∧ ∀ r (S : Small), p r ∈ (d S).val ↔ r ∈ S.val := by
  let E : Small := ⟨∅, countable_empty⟩
  let T (r : C) : Small := ⟨{r}, countable_singleton r⟩
  have step (r : C) : ∃ w, w ∈ (d (T r)).val ∧ w ∉ (d E).val := by
    by_contra! bad
    have eq : meet (T r) E = E := Subtype.ext (inter_empty _)
    have k : d (T r) = d E := Subtype.ext (by
      have sub : (d (T r)).val ⊆ (d E).val := fun _ hx => bad _ hx
      exact (inter_eq_self_of_subset_left sub).symm.trans ((h _ _).symm.trans
        (congrArg (fun a => (d a).val) eq)))
    have he := congrArg (fun s : Small => s.val) (hi k)
    exact (singleton_nonempty r).ne_empty he
  choose p hp using step
  have test (r : C) (S : Small) : p r ∈ (d S).val ↔ r ∈ S.val := by
    constructor
    · intro hr
      by_contra no
      have eq : meet (T r) S = E := by
        apply Subtype.ext
        apply eq_empty_of_forall_notMem
        rintro w ⟨hw, hs⟩
        exact no ((show w = r from hw) ▸ hs)
      apply (hp r).2
      rw [← eq, h]
      exact ⟨(hp r).1, hr⟩
    · intro hr
      have eq : meet (T r) S = T r := Subtype.ext
        (inter_eq_self_of_subset_left (singleton_subset_iff.mpr hr))
      have sub : (d (T r)).val ⊆ (d S).val := by
        have heq := h (T r) S
        rw [eq] at heq
        exact heq.subset.trans inter_subset_right
      exact sub (hp r).1
  refine ⟨p, ?_, test⟩
  intro r t eq
  have h1 := (test t (T t)).mpr (mem_singleton t)
  rw [← eq] at h1
  exact (test r (T t)).mp h1

theorem map_cells {d : Small → Large} (hi : Injective d) (h : Binary d)
    {j : ℕ} {s : Fin j → Set C} (hc : ∀ i, (s i).Countable) (hs : AllCells s) :
    AllCells (reads d ∘ s) := by
  obtain ⟨p, pinj, test⟩ := copy_points hi h
  intro D
  apply infinite_of_injOn_mapsTo pinj.injOn _ (hs D)
  intro r hr
  change {i | p r ∈ reads d (s i)} = D
  refine Eq.trans ?_ (show {i | r ∈ s i} = D from hr)
  ext i
  exact (test r (narrow (s i))).trans (by rw [narrow_val (hc i)]; rfl)

theorem lower_configuration (up : UnaryFree) (extreme : CountExtremal) (hn : 0 < n)
    {a : Large → Large} (ha : Subcopy a) :
    ∃ (d : Small → Large) (j : ℕ) (s : Fin j → Set C),
      IsCopy d ∧ Meets d ∧ Meets (a ∘ d) ∧ 1 ≤ j ∧ j ≤ n ∧ R n = term n j ∧
      (∀ i, (s i).Countable) ∧ AllCells s ∧ AllCells (reads d ∘ s) ∧
      AllCells (reads (a ∘ d) ∘ s) ∧
      Nonempty (Fin (R n) ↪ ↥(Fiber (witness (n := n)) (range a)
        (cl (range (reads (a ∘ d) ∘ s))))) := by
  obtain ⟨d, hd, hm₀, hm, hb⟩ := thin_subcopy up ha
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n)
    ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ (term n)
  obtain ⟨s, sc, cells⟩ := venn j
  obtain ⟨b⟩ := extreme n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 s sc cells
  have hc : ∀ x ∈ cl (range s), x.Countable := by
    apply small_cl
    rintro _ ⟨i, rfl⟩
    exact sc i
  obtain ⟨g⟩ := transport_generators (n := n) hc ha.1 hd.1 hm
  refine ⟨d, j, s, hd, hm₀, hm, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2,
    hmax, sc, cells, map_cells hd.1 (binary_local hd.2.1) sc cells,
    map_cells (ha.1.comp hd.1) hb sc cells, ?_⟩
  have hs : ∀ x ∈ range s, x.Countable := by rintro _ ⟨i, rfl⟩; exact sc i
  rw [show R n = term n j from hmax, range_comp, map_cl hm (finite_range s) hs]
  exact ⟨b.trans g⟩

theorem lower_embed (up : UnaryFree) (extreme : CountExtremal) (hn : 0 < n)
    {a : Large → Large} (ha : Subcopy a) :
    ∃ Z, Nonempty (Fin (R n) ↪ ↥(Fiber (witness (n := n)) (range a) Z)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := lower_configuration up extreme hn ha
  exact ⟨_, h⟩

theorem restrict_bound {f : NSet Large n → Y} {U V : Set Large} {b : ℕ}
    (h : Bounded f U b) (sub : V ⊆ U) : Bounded f V b := by
  intro y
  obtain ⟨g⟩ := h y
  let i : ↥(Fiber f V y) → ↥(Fiber f U y) :=
    fun v => ⟨v.val, v.property.1.trans sub, v.property.2⟩
  exact ⟨(Embedding.mk i (fun _ _ e => Subtype.ext (congrArg (fun x : ↥(Fiber f U y) => x.val) e))).trans g⟩

theorem exact_lower (up : UnaryFree) (bound : CountBound) (extreme : CountExtremal)
    (hn : 0 < n) {a : Large → Large} (ha : Subcopy a) :
    ∃ Z, Nonempty (↥(Fiber (witness (n := n)) (range a) Z) ≃ Fin (R n)) := by
  obtain ⟨Z, ⟨i⟩⟩ := lower_embed up extreme hn ha
  obtain ⟨g⟩ := restrict_bound (global_bound bound hn) (subset_univ (range a)) Z
  obtain ⟨h, hh⟩ := Embedding.schroeder_bernstein g.injective i.injective
  exact ⟨Z, ⟨Equiv.ofBijective h hh⟩⟩


theorem copy_restrict {e : Small → Large} (he : IsCopy e) :
    Subcopy (e ∘ forget) ∧ range (e ∘ forget) ⊆ range e := by
  obtain ⟨hi, _, L, hL, eq⟩ := he
  have h : Injective forget := fun _ _ k => Subtype.ext (congrArg (fun x : Small => x.val) k)
  exact ⟨⟨hi.comp h, L, hL, fun z S hz => eq z (forget S) hz⟩,
    by rintro _ ⟨x, rfl⟩; exact ⟨forget x, rfl⟩⟩

theorem lift_output {Y' : Type*} (f : NSet Large n → Y)
    (g : Y → Y') (hi : Injective g) (h : Regular f) (hc : CountableFibers f) :
    Regular (g ∘ f) ∧ CountableFibers (g ∘ f) := by
  constructor
  · have eq : GoodEq (g ∘ f) = GoodEq f := by
      funext z
      simp only [GoodEq, comp_apply, hi.eq_iff]
    unfold Regular
    rw [eq]
    exact h
  · intro y
    by_cases hy : y ∈ range g
    · obtain ⟨x, rfl⟩ := hy
      exact (hc x).mono fun _ hx => hi hx
    · exact Set.countable_empty.mono fun u hu => (hy ⟨f u, hu⟩).elim

def Achievable (n b : ℕ) : Prop :=
  ∀ (Y : Type v) (f : NSet Large n → Y), Regular f → CountableFibers f →
    ∃ a, Subcopy a ∧ Bounded f (range a) b

theorem least_bound (up : ColorCopy) (free : UnaryFree)
    (bound : CountBound) (extreme : CountExtremal) (hn : 0 < n) :
    IsLeast {b | Achievable.{v} n b} (R n) := by
  constructor
  · intro Y f h hc
    obtain ⟨e, he, h'⟩ := simultaneous_upper (k := fun _ : Unit => n)
      (Out := fun _ => Y) (f := fun _ => f) up bound (fun _ => hn) (fun _ => h) (fun _ => hc)
    obtain ⟨ha, sub⟩ := copy_restrict he
    exact ⟨_, ha, restrict_bound (h' ()) sub⟩
  · intro b hb
    let g : Set (Set C) → ULift.{v} (Set (Set C)) := ULift.up
    have gi : Injective g := fun _ _ e => congrArg ULift.down e
    obtain ⟨hg, hc⟩ := lift_output witness g gi (witness_regular n) (witness_countable n)
    obtain ⟨a, ha, h⟩ := hb _ _ hg hc
    obtain ⟨Z, ⟨i⟩⟩ := lower_embed free extreme hn ha
    obtain ⟨j⟩ := h (g Z)
    let p : ↥(Fiber (witness (n := n)) (range a) Z) →
        ↥(Fiber (g ∘ witness) (range a) (g Z)) :=
      fun u => ⟨u.val, u.property.1, congrArg g u.property.2⟩
    have ip : Injective p := fun _ _ e => Subtype.ext
      (congrArg (fun x : ↥(Fiber (g ∘ witness) (range a) (g Z)) => x.val) e)
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (j ∘ p ∘ i) (j.injective.comp (ip.comp i.injective))

def InjectiveOn (f : NSet Large n → Y) (U : Set Large) : Prop :=
  ∀ u v, u.val ⊆ U → v.val ⊆ U → f u = f v → u = v

theorem one_injective {f : NSet Large n → Y} {U : Set Large} (h : Bounded f U 1) :
    InjectiveOn f U := by
  intro u v hu hv eq
  obtain ⟨g⟩ := h (f u)
  let x : ↥(Fiber f U (f u)) := ⟨u, hu, rfl⟩
  let y : ↥(Fiber f U (f u)) := ⟨v, hv, eq.symm⟩
  exact congrArg (fun w : ↥(Fiber f U (f u)) => w.val)
    (g.injective (Subsingleton.elim (g x) (g y)))

theorem quadruples (free : UnaryFree) (bound : CountBound) (extreme : CountExtremal)
    (h4 : R 4 = 4) :
    Bounded (witness (n := 4)) univ 4 ∧
    ∀ a, Subcopy a → ¬ InjectiveOn (witness (n := 4)) (range a) := by
  refine ⟨h4 ▸ global_bound bound (show 0 < 4 from Nat.zero_lt_succ _), ?_⟩
  intro a ha hinj
  obtain ⟨Z, h⟩ := lower_embed free extreme (show 0 < 4 from Nat.zero_lt_succ _) ha
  rw [h4] at h
  obtain ⟨g⟩ := h
  have bad : (0 : Fin 4) = 1 := g.injective (Subtype.ext
    (hinj (g 0).val (g 1).val (g 0).property.1 (g 1).property.1
      ((g 0).property.2.trans (g 1).property.2.symm)))
  exact (by decide : (0 : Fin 4) ≠ 1) bad

/-- The combined ordinary-reading receiver. The arity and answer type
may depend on the tag. All tags use the very same copy. -/
theorem sharpMultiplicity_ordinary
    (up : ColorCopy) (free : UnaryFree) (bound : CountBound)
    (extreme : CountExtremal) (values : InitialValues) :
    (∀ (I : Type) [Countable I] (m : I → ℕ) (Y : I → Type v)
        (f : ∀ i, NSet Large (m i) → Y i),
      (∀ i, 0 < m i) → (∀ i, Regular (f i)) → (∀ i, CountableFibers (f i)) →
      ∃ e, IsCopy e ∧ ∀ i, Bounded (f i) (range e) (R (m i)) ∧
        (m i = 2 ∨ m i = 3 → InjectiveOn (f i) (range e))) ∧
    (∀ n : ℕ, 0 < n → IsLeast {b | Achievable.{v} n b} (R n) ∧
      Regular (witness (n := n)) ∧ CountableFibers (witness (n := n)) ∧
      Bounded (witness (n := n)) univ (R n) ∧
      ∀ a, Subcopy a → ∃ Z, Nonempty (↥(Fiber (witness (n := n)) (range a) Z) ≃ Fin (R n))) ∧
    InitialValues ∧ Bounded (witness (n := 4)) univ 4 ∧
    ∀ a, Subcopy a → ¬ InjectiveOn (witness (n := 4)) (range a) := by
  obtain ⟨_, h2, h3, h4, _, _⟩ : R 1 = 1 ∧ R 2 = 1 ∧ R 3 = 1 ∧
      R 4 = 4 ∧ R 5 = 11 ∧ R 6 = 55 := by
    simpa only [InitialValues, List.cons.injEq, and_true] using values
  refine ⟨?_, ?_, values, quadruples free bound extreme h4⟩
  · intro I inst m Y f pos hf hc
    obtain ⟨e, he, h⟩ := simultaneous_upper (f := f) up bound pos hf hc
    refine ⟨e, he, fun i => ⟨h i, fun hi => one_injective ?_⟩⟩
    have eq : R (m i) = 1 := hi.elim (fun k => (congrArg R k).trans h2)
      (fun k => (congrArg R k).trans h3)
    exact eq ▸ h i
  · intro m hm
    exact ⟨least_bound up free bound extreme hm, witness_regular m, witness_countable m,
      global_bound bound hm, fun _ ha => exact_lower free bound extreme hm ha⟩

end
end IU324

