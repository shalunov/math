import ActualSecondSignedDTwo
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Constructions
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The regular-open Cohen algebra

The proofs here concern the ground-model complete Boolean algebra,
its antichains and nice names. No generic extension is assumed.
-/

namespace FixedCardinal.Cohen

open Cardinal TopologicalSpace
open scoped Cardinal

universe u v

abbrev RO (I : Type u) := Heyting.Regular (Opens (I → Bool))

noncomputable instance (I : Type u) : CompleteBooleanAlgebra (RO I) :=
  { (inferInstance : BooleanAlgebra (RO I)), Heyting.Regular.gi.liftCompleteLattice with }

abbrev Algebra (κ : Cardinal.{u}) := RO (κ.out × ℕ)

variable {I : Type u}

def carrier (b : RO I) : Set (I → Bool) := b.val

theorem isOpen_carrier (b : RO I) : IsOpen (carrier b) := b.val.isOpen

theorem regular (b : RO I) : interior (closure (carrier b)) = carrier b := by
  have h := congrArg (fun s : Opens (I → Bool) => (s : Set (I → Bool))) b.prop.eq
  simp only [Opens.coe_compl_eq_interior_compl, interior_compl, compl_compl] at h
  exact h

theorem nonempty_carrier {b : RO I} (hb : b ≠ ⊥) : (carrier b).Nonempty := by
  by_contra hn
  exact hb (Heyting.Regular.coe_injective (Opens.ext (Set.not_nonempty_iff_eq_empty.mp hn)))

instance (I : Type u) : Nontrivial (RO I) :=
  ⟨⊤, ⊥, fun he => by
    have h : (fun _ => false) ∈ carrier (⊤ : RO I) := Set.mem_univ _
    rw [he] at h
    exact h⟩

/-- A cylinder specifying the coordinates of a point on a finite support. -/
def cylinder (s : Finset I) (x : I → Bool) : Set (I → Bool) :=
  {y | ∀ i ∈ s, y i = x i}

theorem cylinder_basis {U : Set (I → Bool)} (hU : IsOpen U) {x : I → Bool} (hx : x ∈ U) :
    ∃ s, cylinder s x ⊆ U := by
  obtain ⟨s, v, hv, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨s, fun y hy => hsub ?_⟩
  intro i hi
  rw [hy i hi]
  exact (hv i hi).2

/-- In a disjoint family, two chosen cylinders must disagree on a
coordinate occurring in both supports. -/
theorem conflict {s t : Finset I} {x y : I → Bool}
    (h : Disjoint (cylinder s x) (cylinder t y)) :
    ∃ i ∈ s, i ∈ t ∧ x i ≠ y i := by
  classical
  by_contra! hn
  let z (i : I) := if i ∈ s then x i else y i
  have hz : z ∈ cylinder s x := fun i hi => ite_eq_left hi
  apply Set.disjoint_left.mp h hz
  intro i hi
  by_cases hs : i ∈ s
  · exact (ite_eq_left hs).trans (hn i hs hi)
  · exact ite_eq_right hs

/-- Bound the support sizes first. Choose one cylinder. Every other
member uses one of its finitely many coordinates. Fixing a coordinate
and its value lets us delete it without losing any pairwise conflict. -/
private theorem bounded_ccc {A : Type v} (x : A → I → Bool) (n : ℕ)
    (s : A → Finset I) (T : Set A)
    (hn : ∀ a ∈ T, (s a).card ≤ n)
    (hc : T.Pairwise (fun a b => ∃ i ∈ s a, i ∈ s b ∧ x a i ≠ x b i)) :
    T.Countable := by
  classical
  induction n generalizing s T with
  | zero =>
    apply Set.Subsingleton.countable
    intro a ha b hb
    by_contra hab
    obtain ⟨i, hi, _⟩ := hc ha hb hab
    exact (Finset.card_pos.mpr ⟨i, hi⟩).not_ge (hn a ha)
  | succ n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Set.countable_empty
    let U (i : I) (b : Bool) := {c ∈ T | i ∈ s c ∧ x c i = b}
    have hu (i : I) (b : Bool) : (U i b).Countable := by
      refine ih (fun c => (s c).erase i) (U i b) ?_ ?_
      · rintro c ⟨ht, hi, _⟩
        rw [Finset.card_erase_of_mem hi]
        exact Nat.sub_le_of_le_add (hn c ht)
      · rintro c ⟨ht, _, hc'⟩ d ⟨ht', _, hd'⟩ hne
        obtain ⟨j, hj, hj', he⟩ := hc ht ht' hne
        have hji : j ≠ i := by
          rintro rfl
          exact he (hc'.trans hd'.symm)
        exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩,
          Finset.mem_erase.mpr ⟨hji, hj'⟩, he⟩
    have hct : (⋃ i ∈ s a, ⋃ b, U i b).Countable :=
      (s a).countable_toSet.biUnion (fun i _ => Set.countable_iUnion (hu i))
    apply (hct.insert a).mono
    intro c ht
    by_cases he : a = c
    · exact Or.inl he.symm
    obtain ⟨i, hi, hi', _⟩ := hc ha ht he
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi,
      Set.mem_iUnion.mpr ⟨x c i, ht, hi', rfl⟩⟩)

/-- Countable chain condition for every number of Cohen coordinates. -/
theorem ccc {A : Type v} (b : A → RO I) (hne : ∀ a, b a ≠ ⊥)
    (hd : Pairwise (fun a c => Disjoint (b a) (b c))) : Countable A := by
  choose x hx using fun a => nonempty_carrier (hne a)
  choose s hs using fun a => cylinder_basis (isOpen_carrier (b a)) (hx a)
  have hc (a c : A) (hne' : a ≠ c) : ∃ i ∈ s a, i ∈ s c ∧ x a i ≠ x c i := by
    apply conflict
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hbot : b a ⊓ b c ≤ ⊥ := disjoint_iff_inf_le.mp (hd hne')
    exact (hbot : carrier (b a ⊓ b c) ⊆ (∅ : Set _))
      (show z ∈ carrier (b a ⊓ b c) from ⟨hs a hz, hs c hz'⟩)
  have hct (n : ℕ) : {a | (s a).card ≤ n}.Countable :=
    bounded_ccc x n s _ (fun _ h => h) (fun _ _ _ _ => hc _ _)
  apply Set.countable_univ_iff.mp
  exact (Set.countable_iUnion hct).mono (fun a _ => Set.mem_iUnion.mpr ⟨(s a).card, Nat.le_refl _⟩)

/-- A finite bit assignment gives a clopen set. Inconsistent assignments
are allowed in the coding type and simply give the bottom element. -/
def basic (s : Finset (I × Bool)) : RO I := by
  let U := ⋂ p ∈ s, {x : I → Bool | x p.1 = p.2}
  have ho : IsOpen U := s.finite_toSet.isOpen_biInter fun p _ =>
    (isOpen_discrete ({p.2} : Set Bool)).preimage (show Continuous (fun x : I → Bool => x p.1) from continuous_apply p.1)
  have hc : IsClosed U := isClosed_biInter fun p _ =>
    isClosed_eq (continuous_apply p.1) continuous_const
  refine ⟨⟨U, ho⟩, Opens.ext ?_⟩
  simp only [Opens.coe_compl_eq_interior_compl, interior_compl, compl_compl]
  exact (congrArg interior hc.closure_eq).trans ho.interior_eq

theorem mem_basic {s : Finset (I × Bool)} {x : I → Bool} :
    x ∈ carrier (basic s) ↔ ∀ p ∈ s, x p.1 = p.2 := by
  change x ∈ (⋂ p ∈ s, {x : I → Bool | x p.1 = p.2}) ↔ _
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]

theorem basic_dense (b : RO I) (hb : b ≠ ⊥) :
    ∃ s, basic s ≠ ⊥ ∧ basic s ≤ b := by
  classical
  obtain ⟨x, hx⟩ := nonempty_carrier hb
  obtain ⟨s, hs⟩ := cylinder_basis (isOpen_carrier b) hx
  let g (i : I) := (i, x i)
  refine ⟨s.image g, ?_, ?_⟩
  · have h : x ∈ carrier (basic (s.image g)) := by
      apply mem_basic.mpr
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      rfl
    intro he
    rw [he] at h
    exact h
  · intro y hy
    exact hs (fun i hi => mem_basic.mp hy (g i) (Finset.mem_image_of_mem g hi))

/-- Every regular open is the Boolean supremum of a countable family
of pairwise disjoint cylinders. Take a maximal family below it. -/
theorem countable_basis (b : RO I) :
    ∃ S : Set (Finset (I × Bool)), S.Countable ∧ S.PairwiseDisjoint basic ∧
      sSup (basic '' S) = b := by
  let F : Set (Set (Finset (I × Bool))) := {S |
    (∀ s ∈ S, basic s ≠ ⊥ ∧ basic s ≤ b) ∧ S.PairwiseDisjoint basic}
  have chain (c : Set (Set (Finset (I × Bool)))) (hc : c ⊆ F)
      (hl : IsChain (· ⊆ ·) c) : ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    · intro s hs
      obtain ⟨u, hu, hsu⟩ := Set.mem_sUnion.mp hs
      exact (hc hu).1 _ hsu
    · intro s hs t ht hst
      obtain ⟨u, hu, hsu⟩ := Set.mem_sUnion.mp hs
      obtain ⟨v, hv, htv⟩ := Set.mem_sUnion.mp ht
      obtain ⟨w, hw, huw, hvw⟩ := hl.directedOn _ hu _ hv
      exact (hc hw).2 (huw hsu) (hvw htv) hst
  obtain ⟨S, hS, hmax⟩ := zorn_subset F chain
  have hct : Countable S := ccc (fun s : S => basic s.val)
    (fun s => (hS.1 s s.property).1)
    (fun a c h => hS.2 a.property c.property (fun he => h (Subtype.ext he)))
  refine ⟨S, hct, hS.2, le_antisymm ?_ ?_⟩
  · apply sSup_le
    rintro _ ⟨s, hs, rfl⟩
    exact (hS.1 s hs).2
  · rw [← disjoint_compl_right_iff]
    by_contra hn
    obtain ⟨s, hne, hs⟩ := basic_dense _ (mt disjoint_iff.mpr hn)
    have hle := hs.trans inf_le_left
    have hdis : Disjoint (basic s) (sSup (basic '' S)) :=
      le_compl_iff_disjoint_right.mp (hs.trans inf_le_right)
    have hd (t) (ht : t ∈ S) : Disjoint (basic s) (basic t) :=
      hdis.mono_right (le_sSup (Set.mem_image_of_mem _ ht))
    have hin : insert s S ∈ F := by
      refine ⟨?_, Set.pairwiseDisjoint_insert.mpr ⟨hS.2, fun t ht _ => hd t ht⟩⟩
      rintro t (rfl | ht)
      · exact ⟨hne, hle⟩
      · exact hS.1 t ht
    have hmem : s ∈ S := hmax hin (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hne (disjoint_self.mp (hd s hmem))

/-- Counting countable subsets by enumerating with one extra symbol,
which also codes the empty subset. -/
theorem countable_subsets {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    {X : Type u} (hX : #X ≤ κ) : #{s : Set X // s.Countable} ≤ κ := by
  let code (s : {s : Set X // s.Countable}) := insert none (some '' s.val)
  have hc (s) : ∃ f : ℕ → Option X, code s = Set.range f :=
    ((s.property.image some).insert none).exists_eq_range (Set.insert_nonempty _ _)
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro s t he
    have h : code s = code t := by rw [hf, hf, he]
    apply Subtype.ext
    ext x
    have hx : some x ∈ code s ↔ some x ∈ code t := by rw [h]
    simpa [code] using hx
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0, mk_option]
  exact (power_le_power_right (add_le_of_le hκ hX (one_lt_aleph0.le.trans hκ))).trans_eq hp

variable {κ : Cardinal.{u}}

/-- The algebra itself has size at most κ when κ is closed under
countable powers. The presentation uses finite subsets of κ × ω × 2. -/
theorem algebra_le (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : #(Algebra κ) ≤ κ := by
  let C := Finset ((κ.out × ℕ) × Bool)
  have hc : #C ≤ κ := by
    have : Infinite κ.out := aleph0_le_mk_iff.mp (by rw [mk_out]; exact hκ)
    rw [show #C = #((κ.out × ℕ) × Bool) from mk_finset_of_infinite _,
      mk_prod, lift_uzero, mk_prod, lift_uzero, mk_out, mk_nat, lift_aleph0]
    exact mul_le_of_le hκ (mul_le_of_le hκ le_rfl hκ)
      ((lift_le_aleph0.mpr mk_le_aleph0).trans hκ)
  choose S hs _ hd using fun b : Algebra κ => countable_basis b
  let code (b : Algebra κ) : {s : Set C // s.Countable} := ⟨S b, hs b⟩
  have hinj : Function.Injective code := by
    intro b c he
    have hh : S b = S c := congrArg Subtype.val he
    exact (hd b).symm.trans (by rw [hh, hd])
  exact (mk_le_of_injective hinj).trans (countable_subsets hκ hp hc)

/-- A Boolean partition is a name for one member of a fixed ground set.
Unused labels are assigned bottom. -/
def IsPartition {L : Type v} (f : L → Algebra κ) : Prop :=
  Pairwise (fun i j => Disjoint (f i) (f j)) ∧ iSup f = ⊤

abbrev Partition (κ : Cardinal.{u}) (L : Type v) := {f : L → Algebra κ // IsPartition f}

theorem countable_support {L : Type v} {f : L → Algebra κ}
    (hf : Pairwise (fun i j => Disjoint (f i) (f j))) :
    {i | f i ≠ ⊥}.Countable := by
  apply Set.countable_coe_iff.mp
  exact ccc (fun i : {j // f j ≠ ⊥} => f i) (fun i => i.property)
    (fun _ _ h => hf (fun he => h (Subtype.ext he)))

theorem partitions_le (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) {L : Type u} (hL : #L ≤ κ) :
    #(Partition κ L) ≤ κ := by
  let code (f : Partition κ L) : {s : Set (L × Algebra κ) // s.Countable} :=
    ⟨(fun i => (i, f.val i)) '' {i | f.val i ≠ ⊥}, (countable_support f.property.1).image _⟩
  have hdet (f g : Partition κ L) (he : code f = code g) (i : L) (hi : f.val i ≠ ⊥) :
      f.val i = g.val i := by
    have hh : (i, f.val i) ∈ (code g).val := he ▸ (show (i, f.val i) ∈ (code f).val
      from ⟨i, hi, rfl⟩)
    obtain ⟨j, _, h⟩ := hh
    obtain ⟨rfl, heq⟩ := Prod.mk.inj h
    exact heq.symm
  have hinj : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    funext i
    by_cases h : f.val i = ⊥
    · by_cases h' : g.val i = ⊥
      · exact h.trans h'.symm
      · exact (hdet g f he.symm i h').symm
    · exact hdet f g he i h
  refine (mk_le_of_injective hinj).trans (countable_subsets hκ hp ?_)
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le hκ hL (algebra_le hκ hp)

/-- An ordinary nice name for a binary sequence specifies one truth
value in the algebra for each bit. -/
abbrev RealName (κ : Cardinal.{u}) := ℕ → Algebra κ

def coord (a : κ.out) : RealName κ := fun n => basic {((a, n), true)}

theorem mem_coord {a : κ.out} {n : ℕ} {x : κ.out × ℕ → Bool} :
    x ∈ carrier (coord a n) ↔ x (a, n) = true := by
  simp [coord, mem_basic]

/-- Boolean value of bit-by-bit equality. -/
noncomputable def eqVal (x y : RealName κ) : Algebra κ :=
  ⨅ n, (x n ⇨ y n) ⊓ (y n ⇨ x n)

/-- Distinct coordinates have Boolean equality value bottom. Every
nonempty open cylinder admits an extension making a fresh bit different. -/
theorem coord_ne {a b : κ.out} (hab : a ≠ b) :
    eqVal (coord a) (coord b) = ⊥ := by
  classical
  by_contra hn
  obtain ⟨x, hx⟩ := nonempty_carrier hn
  obtain ⟨s, hs⟩ := cylinder_basis (isOpen_carrier _) hx
  obtain ⟨n, hn'⟩ := Infinite.exists_notMem_finset (s.image Prod.snd)
  let y (p : κ.out × ℕ) := if p.2 = n then decide (p.1 = a) else x p
  have hy : y ∈ carrier (eqVal (coord a) (coord b)) := by
    apply hs
    intro p hp
    exact ite_eq_right (fun h => hn' (Finset.mem_image.mpr ⟨p, hp, h⟩))
  have ha : y ∈ carrier (coord a n) := mem_coord.mpr (by simp [y])
  have hb : y ∉ carrier (coord b n) := by simp [mem_coord, y, hab.symm]
  have hle : eqVal (coord a) (coord b) ⊓ coord a n ≤ coord b n := by
    apply le_himp_iff.mp
    exact (iInf_le (fun k => (coord a k ⇨ coord b k) ⊓ (coord b k ⇨ coord a k)) n).trans
      inf_le_left
  exact hb (hle (show y ∈ carrier (eqVal (coord a) (coord b) ⊓ coord a n) from ⟨hy, ha⟩))

theorem coord_injective (κ : Cardinal.{u}) : Function.Injective (coord (κ := κ)) := by
  intro a b h
  by_contra hab
  have ht := coord_ne hab
  rw [h] at ht
  simp [eqVal] at ht

theorem algebra_card (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : #(Algebra κ) = κ := by
  classical
  have hi : Function.Injective (fun a : κ.out => coord a 0) := by
    intro a b h
    let x (p : κ.out × ℕ) := decide (p.1 = a)
    have hx : x ∈ carrier (coord a 0) := mem_coord.mpr (by simp [x])
    change coord a 0 = coord b 0 at h
    rw [h] at hx
    exact (of_decide_eq_true (mem_coord.mp hx)).symm
  exact le_antisymm (algebra_le hκ hp) ((mk_out κ).symm.trans_le (mk_le_of_injective hi))

theorem realName_card (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : #(RealName κ) = κ := by
  rw [RealName, mk_arrow, lift_uzero, mk_nat, lift_aleph0, algebra_card hκ hp, hp]

end FixedCardinal.Cohen
