import SharpMultiplicities
import IU324Comparison

/-!
Corollary 3.2.4, Sharp multiplicities, ordinary reading.
Canonical-Equivalences.tex, ce:thm:rainbow, lines 314–353.
The finite calculation takes place on the receiver's actual unordered
families of subsets of Cantor space. No ordering is part of a generator.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

open Set Function CE
namespace IU324
noncomputable section
universe v

namespace OrdinaryCount
variable {n j : ℕ} {α : Type} {Z U V B : Set (Set C)} {x : Set C}

theorem card_of_size {A : Set α} (h : HasSize n A) : A.ncard = n := by
  obtain ⟨s,hi,rfl⟩ := h
  rw [ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem size_of_card {A : Set α} (h : A.Finite) (e : A.ncard = n) : HasSize n A := by
  let _ := h.fintype
  let q : Fin n ≃ A := (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard A).trans e)).symm
  refine ⟨Subtype.val ∘ q,Subtype.val_injective.comp q.injective,Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact (q i).property
  · intro hy
    obtain ⟨i,hi⟩ := q.surjective ⟨y,hy⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem monotone (h : U ⊆ V) : cl U ⊆ cl V := by
  rintro z ⟨D,sd,p,e⟩
  exact ⟨D,sd.trans h,p,e⟩

/-- Flatten a nonempty intersection of nonempty intersections. The family
of all original factors containing the meet includes every representing
subfamily. This also works when the resulting meet is the empty set. -/
theorem flatten (h : V ⊆ cl U) (p : V.Nonempty) : ⋂₀ V ∈ cl U := by
  let F := {b ∈ U | ⋂₀ V ⊆ b}
  have inc (a) (ha : a ∈ V) (D : Set (Set C)) (s : D ⊆ U) (e : ⋂₀ D = a) : D ⊆ F := by
    intro b hb
    refine ⟨s hb,(sInter_subset_of_mem ha).trans ?_⟩
    rw [← e]
    exact sInter_subset_of_mem hb
  have pos : F.Nonempty := by
    obtain ⟨a,ha⟩ := p
    obtain ⟨D,s,q,e⟩ := h ha
    exact q.mono (inc a ha D s e)
  refine ⟨F,fun _ hb => hb.1,pos,Subset.antisymm ?_ ?_⟩
  · intro r hr
    apply mem_sInter.mpr
    intro a ha
    obtain ⟨D,s,_,e⟩ := h ha
    exact (congrArg (fun b => r ∈ b) e).mp
      (mem_sInter.mpr fun b hb => mem_sInter.mp hr b (inc a ha D s e hb))
  · exact fun _ hr => mem_sInter.mpr fun _ hb => hb.2 hr

theorem closed (U : Set (Set C)) : cl (cl U) = cl U := by
  refine Subset.antisymm ?_ (self_cl _)
  rintro _ ⟨_,s,p,rfl⟩
  exact flatten s p

/-- In particular there is no nullary meet in this definition. -/
def indispensable (Z : Set (Set C)) : Set (Set C) :=
  {x ∈ Z | x ∉ cl {y ∈ Z | x ⊂ y}}

theorem inside (Z : Set (Set C)) : indispensable Z ⊆ Z := fun _ hx => hx.1

theorem necessary (e : cl U = Z) : indispensable Z ⊆ U := by
  intro x hx
  have sb : U ⊆ Z := (self_cl U).trans e.subset
  obtain ⟨D,s,p,eq⟩ := e.symm.subset hx.1
  by_contra no
  apply hx.2
  refine ⟨D,fun y hy => ⟨sb (s hy),?_,?_⟩,p,eq⟩
  · rw [← eq]
    exact sInter_subset_of_mem hy
  · intro sub
    have hxy : x ⊆ y := by rw [← eq]; exact sInter_subset_of_mem hy
    exact no ((Subset.antisymm sub hxy) ▸ s hy)

/-- Descend from a maximal failure. Every strict superset in Z must
already be generated, so flattening their meet contradicts failure. -/
theorem generate (fin : Z.Finite) (hz : cl Z = Z) : cl (indispensable Z) = Z := by
  refine Subset.antisymm ((monotone (inside Z)).trans hz.subset) ?_
  intro z hz'
  by_contra no
  obtain ⟨x,hx,mx⟩ := (fin.sdiff (t:=cl (indispensable Z))).exists_maximal ⟨z,hz',no⟩
  apply hx.2
  apply self_cl
  refine ⟨hx.1,?_⟩
  rintro ⟨D,s,p,eq⟩
  have sub : D ⊆ cl (indispensable Z) := by
    intro y hy
    obtain ⟨hy',lt⟩ := s hy
    by_contra h
    exact lt.2 (mx (y:=y) ⟨hy',h⟩ lt.1)
  exact hx.2 (eq ▸ flatten sub p)

theorem closure_size (s : U.Finite) : (cl U).ncard ≤ 2 ^ U.ncard - 1 := by
  let P := 𝒫 U \ {∅}
  have fin : P.Finite := s.powerset.sdiff
  have e : cl U = (fun d => ⋂₀ d) '' P := by
    ext z
    constructor
    · rintro ⟨D,t,p,k⟩
      exact ⟨D,⟨t,p.ne_empty⟩,k⟩
    · rintro ⟨D,⟨t,p⟩,k⟩
      exact ⟨D,t,nonempty_iff_ne_empty.mpr p,k⟩
  have card : P.ncard = 2 ^ U.ncard - 1 := by
    rw [show P = 𝒫 U \ {∅} from rfl,ncard_sdiff_singleton_of_mem
      (show ∅ ∈ 𝒫 U from empty_subset _),ncard_powerset U s]
  rw [e,← card]
  exact ncard_image_le fin

/-- The unlabelled choices of the extra members are literal subsets. -/
def choices (U : Set (Set C)) (k : ℕ) := {T ⊆ U | T.ncard = k}

def enumerate (s : U.Finite) (k : ℕ) : ↥(choices U k) ≃ Fin (U.ncard.choose k) := by
  have fin : (choices U k).Finite := s.powerset.subset (fun _ ht => ht.1)
  letI := fin.fintype
  exact Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard _).trans (ncard_powerset_ncard s k))

theorem extras_card (s : U.Finite) (e : cl U = Z) (h : U.ncard = n) :
    (U \ indispensable Z).ncard = n - (indispensable Z).ncard := by
  rw [ncard_sdiff' (necessary e) s,h]

def extraEmbedding (n : ℕ) (Z : Set (Set C)) :
    Generators n Z ↪ ↥(choices (Z \ indispensable Z) (n - (indispensable Z).ncard)) where
  toFun u := ⟨u.val \ indispensable Z,fun _ hx =>
    ⟨u.property.2.subset (self_cl _ hx.1),hx.2⟩,
    extras_card u.property.1.finite u.property.2 (card_of_size u.property.1)⟩
  inj' := by
    intro a b h
    have eq : a.val \ indispensable Z = b.val \ indispensable Z :=
      congrArg Subtype.val h
    apply Subtype.ext
    have recover (u : Generators n Z) : u.val \ indispensable Z ∪ indispensable Z = u.val :=
      sdiff_union_of_subset (necessary u.property.2)
    exact (recover a).symm.trans ((congrArg (· ∪ indispensable Z) eq).trans (recover b))

theorem countBound : CountBound := by
  intro n pos Z fin
  by_cases h : Nonempty (Generators n Z)
  · obtain ⟨u⟩ := h
    let J := indispensable Z
    have jf : J.Finite := fin.subset (inside _)
    have gen : cl J = Z := generate fin (by rw [← u.property.2]; exact closed _)
    have jle : J.ncard ≤ n := (ncard_le_ncard (necessary u.property.2)
      u.property.1.finite).trans_eq (card_of_size u.property.1)
    have jpos : 1 ≤ J.ncard := by
      obtain ⟨s,_,eq⟩ := u.property.1
      have p : s ⟨0,pos⟩ ∈ Z := u.property.2.subset (self_cl _ (eq ▸ mem_range_self _))
      obtain ⟨D,t,ne,_⟩ := gen.symm.subset p
      exact (ncard_pos jf).mpr (ne.mono t)
    have lim : Z.ncard ≤ 2 ^ J.ncard - 1 := gen ▸ closure_size jf
    have cap : (Z \ J).ncard ≤ 2 ^ J.ncard - 1 - J.ncard := by
      rw [ncard_sdiff' (inside Z) fin]
      exact Nat.sub_le_sub_right lim _
    have bound : (Z \ J).ncard.choose (n - J.ncard) ≤ R n :=
      (Nat.choose_le_choose _ cap).trans
        (Finset.le_sup (f:=term n) (Finset.mem_Icc.mpr ⟨jpos,jle⟩))
    exact ⟨((extraEmbedding n Z).trans (enumerate (fin.sdiff (t:=J)) _).toEmbedding).trans
      (Fin.castLEEmb bound)⟩
  · exact ⟨⟨fun a => (h ⟨a⟩).elim,fun a => (h ⟨a⟩).elim⟩⟩

theorem initialValues : InitialValues := by
  unfold InitialValues R term
  decide


/-- The actual nonempty-index meet written as a test on columns. -/
def value (s : Fin j → Set C) (D : Set (Fin j)) : Set C :=
  {r | D ⊆ {i | r ∈ s i}}

theorem singleton_value (s : Fin j → Set C) (i : Fin j) :
    value s {i} = s i := Set.ext fun _ => singleton_subset_iff

theorem detect {s : Fin j → Set C} (h : AllCells s) {D E : Set (Fin j)}
    (inc : value s D ⊆ value s E) : E ⊆ D := by
  obtain ⟨r,hr⟩ := (h D).nonempty
  have eq : {i | r ∈ s i} = D := hr
  have ha : r ∈ value s D := eq.symm.subset
  exact (show E ⊆ {i | r ∈ s i} from inc ha).trans eq.subset

theorem value_injective {s : Fin j → Set C} (h : AllCells s) : Injective (value s) :=
  fun _ _ e => Subset.antisymm (detect h e.symm.subset) (detect h e.subset)

theorem rows_injective {s : Fin j → Set C} (h : AllCells s) : Injective s := by
  intro i k eq
  have e : ({i} : Set (Fin j)) = {k} :=
    value_injective h (by rw [singleton_value,singleton_value,eq])
  exact singleton_injective e

theorem value_range (s : Fin j → Set C) :
    cl (range s) = value s '' (𝒫 (univ : Set (Fin j)) \ {∅}) := by
  apply Set.ext
  intro z
  rw [cl_range]
  constructor
  · rintro ⟨D,p,e⟩
    exact ⟨D,⟨subset_univ _,p.ne_empty⟩,(Set.ext e).symm⟩
  · rintro ⟨D,⟨_,p⟩,rfl⟩
    exact ⟨D,nonempty_iff_ne_empty.mpr p,fun _ => Iff.rfl⟩

theorem full_count {s : Fin j → Set C} (h : AllCells s) :
    (cl (range s)).ncard = 2 ^ j - 1 := by
  rw [value_range,ncard_image_of_injective _ (value_injective h),
    ncard_sdiff_singleton_of_mem (show ∅ ∈ 𝒫 (univ : Set (Fin j)) from empty_subset _),
    ncard_powerset _ (finite_univ),ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

/-- A generator indexed by a singleton has no strict superset among
nonempty-index meets. Hence all the original rows are forced. -/
theorem full_basis {s : Fin j → Set C} (h : AllCells s) :
    indispensable (cl (range s)) = range s := by
  refine Subset.antisymm (necessary rfl) ?_
  rintro _ ⟨i,rfl⟩
  refine ⟨self_cl _ (mem_range_self i),?_⟩
  rintro ⟨D,sub,⟨y,hy⟩,_⟩
  obtain ⟨t,lt⟩ := sub hy
  rw [value_range] at t
  obtain ⟨E,⟨_,ne⟩,rfl⟩ := t
  have inc : value s {i} ⊆ value s E := (singleton_value s i).subset.trans lt.1
  have sb := detect h inc
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr (show E ≠ ∅ from ne)
  have eq : k = i := sb hk
  exact lt.2 (fun _ hz => (eq ▸ (show _ ∈ s k from hz hk)))

theorem slots_count {s : Fin j → Set C} (h : AllCells s) :
    (cl (range s) \ range s).ncard = 2 ^ j - 1 - j := by
  rw [ncard_sdiff (self_cl _) (finite_range _),full_count h,
    ncard_range_of_injective (rows_injective h),Nat.card_eq_fintype_card,Fintype.card_fin]

/-- A choice of extras is recovered by deleting precisely the forced
members. All the chosen sets are genuine members of this same closure. -/
theorem adjoin_choice (hU : U.Finite) (sz : U.ncard = j) (le : j ≤ n)
    (ht : V ∈ choices (cl U \ U) (n-j)) :
    HasSize n (U ∪ V) ∧ cl (U ∪ V) = cl U ∧ (U ∪ V) \ U = V := by
  have t : V ⊆ cl U \ U := ht.1
  have sv : V ⊆ cl U := t.trans sdiff_subset
  have hv := (finite_cl hU).subset sv
  have d : Disjoint U V := disjoint_left.mpr fun _ hu hy => (t hy).2 hu
  refine ⟨size_of_card (hU.union hv) ?_,Subset.antisymm ?_ (monotone subset_union_left),?_⟩
  · rw [ncard_union_eq d hU hv,sz,ht.2,Nat.add_sub_of_le le]
  · exact (monotone (union_subset (self_cl U) sv)).trans (closed U).subset
  · exact Set.ext fun _ => ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,(t h).2⟩⟩

def appendExtras (hU : U.Finite) (sz : U.ncard = j) (le : j ≤ n) :
    ↥(choices (cl U \ U) (n-j)) ↪ Generators n (cl U) where
  toFun T := ⟨U ∪ T.val,(adjoin_choice hU sz le T.property).1,
    (adjoin_choice hU sz le T.property).2.1⟩
  inj' := by
    intro A B h
    have e : U ∪ A.val = U ∪ B.val := congrArg Subtype.val h
    exact Subtype.ext ((adjoin_choice hU sz le A.property).2.2.symm.trans
      ((congrArg (· \ U) e).trans (adjoin_choice hU sz le B.property).2.2))

theorem countExtremal : CountExtremal := by
  intro n j _ le s _ h
  have size : (range s).ncard = j := card_of_size ⟨s,rows_injective h,rfl⟩
  have fin : (cl (range s) \ range s).Finite := (finite_cl (finite_range s)).sdiff
  have eq : (cl (range s) \ range s).ncard.choose (n-j) = term n j := by
    rw [slots_count h,term]
  let q : ↥(choices (cl (range s) \ range s) (n-j)) ≃ Fin (term n j) :=
    (enumerate fin _).trans (finCongr eq)
  exact ⟨q.symm.toEmbedding.trans (appendExtras (finite_range s) size le)⟩

end OrdinaryCount

open OrdinaryCount

/-- The ordinary reading, simultaneously for countable families of all
positive arities, with exact attainment on every admissible image. -/
theorem printed_sharp_multiplicities_ZFC :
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
    ∀ a, Subcopy a → ¬ InjectiveOn (witness (n := 4)) (range a) :=
  sharpMultiplicity_of_finite countBound countExtremal initialValues

/-- The same common thinning can be taken inside a prescribed copy. -/
theorem printed_prescribed_ZFC {a : Large → Large} (ha : Subcopy a)
    {I : Type} [Countable I] {k : I → ℕ} {Out : I → Type v}
    {f : ∀ i, NSet Large (k i) → Out i} (pos : ∀ i, 0 < k i)
    (hf : ∀ i, Regular (f i)) (hc : ∀ i, CountableFibers (f i)) :
    ∃ c, Subcopy c ∧ range c ⊆ range a ∧
      (∀ i, Bounded (f i) (range c) (R (k i)) ∧
        (k i = 2 ∨ k i = 3 → InjectiveOn (f i) (range c))) ∧
      (∀ n : ℕ, 0 < n →
        ∃ Z, Nonempty (↥(Fiber (witness (n := n)) (range c) Z) ≃ Fin (R n))) ∧
      ¬ InjectiveOn (witness (n := 4)) (range c) :=
  sharpMultiplicity_prescribed countBound countExtremal initialValues ha pos hf hc

end
end IU324
