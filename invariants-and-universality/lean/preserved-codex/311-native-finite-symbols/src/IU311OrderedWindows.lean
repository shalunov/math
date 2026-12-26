import IU311MarkedBank

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.Chapter4.Interval1873Gregory
open scoped Classical Topology

namespace IU311OrderedWindows

abbrev Array (ι : Type*) := (ι × ℕ) → Cantor

def slotSwap {ι : Type*} (m : ℕ) (i : ι × ℕ) : ι × ℕ :=
  (i.1,blockSwapFun m i.2)

theorem slotSwap_involutive {ι : Type*} (m : ℕ) :
    Involutive (slotSwap (ι := ι) m) := by
  intro p
  exact Prod.ext rfl (blockSwap_involutive m p.2)

def swap {ι : Type*} (m : ℕ) : Array ι ≃ₜ Array ι where
  toEquiv :=
    ⟨fun x i => x (slotSwap m i), fun x i => x (slotSwap m i),
      fun x => funext fun i => congrArg x (slotSwap_involutive m i),
      fun x => funext fun i => congrArg x (slotSwap_involutive m i)⟩
  continuous_toFun := continuous_pi fun i => continuous_apply (slotSwap m i)
  continuous_invFun := continuous_pi fun i => continuous_apply (slotSwap m i)

def rowRange {ι : Type*} (x : Array ι) (a : ι) : Set Cantor :=
  range (fun i : ℕ => x (a,i))

theorem rowRange_swap {ι : Type*} (m : ℕ) (x : Array ι) (a : ι) :
    rowRange (swap m x) a = rowRange x a := by
  ext y
  constructor
  · rintro ⟨i,e⟩
    exact ⟨blockSwapFun m i,e⟩
  · rintro ⟨i,e⟩
    exact ⟨blockSwapFun m i, (congrArg (fun j => x (a,j)) (blockSwap_involutive m i)).trans e⟩

/-- One explicitly selected block permutation joins any two finite windows
in the same physical countable-stream chart. -/
theorem swaps_transitive {ι : Type*} (U V : Set (Array ι)) (hU : IsOpen U) (hV : IsOpen V)
    (nU : U.Nonempty) (nV : V.Nonempty) :
    ∃ m : ℕ, ∃ z ∈ U, swap m z ∈ V := by
  obtain ⟨x,xU⟩ := nU
  obtain ⟨y,yV⟩ := nV
  have u := hU.mem_nhds xU
  have v := hV.mem_nhds yV
  rw [nhds_pi] at u v
  obtain ⟨I,P,pP,pU⟩ := Filter.mem_pi'.mp u
  obtain ⟨J,Q,pQ,qV⟩ := Filter.mem_pi'.mp v
  let m := (I ∪ J).sup Prod.snd + 1
  have large {p : ι × ℕ} (h : p ∈ I ∪ J) : p.2 < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) h)
  let z : Array ι := fun i => if i.2 < m then x i else y (i.1,i.2-m)
  have zU : z ∈ U := by
    apply pU
    intro i hi
    have lt := large (Finset.mem_union_left J hi)
    rw [show z i = x i from ite_eq_left lt]
    exact mem_of_mem_nhds (pP i)
  have b (a : ι × ℕ) (h : a.2 < m) : swap m z a = y a := by
    change z (a.1,blockSwapFun m a.2) = y a
    rw [show blockSwapFun m a.2 = a.2+m from ite_eq_left h]
    have no : ¬ a.2 + m < m := by omega
    change (if a.2+m<m then x (a.1,a.2+m) else y (a.1,(a.2+m)-m)) = y a
    simp [no]
  refine ⟨m,z,zU,qV ?_⟩
  intro i hi
  rw [b i (large (Finset.mem_union_right I hi))]
  exact mem_of_mem_nhds (pQ i)

theorem fiber_dichotomy {ι T : Type*} [Countable ι] (f : Array ι → T) (d : T)
    (hf : ∀ x y, (∀ a, rowRange x a = rowRange y a) → f x = f y)
    (bp : BaireMeasurableSet {x | f x = d}) :
    {x | f x = d} ∈ residual (Array ι) ∨ {x | f x ≠ d} ∈ residual (Array ι) := by
  have inv : ∀ F ∈ range (swap (ι := ι)), ∀ x, (F x) ∈ {x | f x = d} ↔ x ∈ {x | f x = d} := by
    rintro _ ⟨m,rfl⟩ x
    change (f (swap m x) = d) ↔ f x = d
    rw [hf (swap m x) x (rowRange_swap m x)]
  exact residualDichotomy_of_transitive _ bp _ inv
    (fun U V hu hv nu nv => by
      obtain ⟨m,z,zu,zv⟩ := swaps_transitive U V hu hv nu nv
      exact ⟨swap m, mem_range_self m,z,zu,zv⟩)

theorem generic_color {ι T : Type*} [Countable ι] (f : Array ι → T)
    (hcount : (range f).Countable)
    (hf : ∀ x y, (∀ a, rowRange x a = rowRange y a) → f x = f y)
    (bp : ∀ d, BaireMeasurableSet {x | f x = d}) :
    ∃ d, {x | f x = d} ∈ residual (Array ι) := by
  by_contra hn
  let inst : Countable (range f) := hcount
  have h : (⋂ d : range f, {x | f x ≠ d.val}) ∈ residual (Array ι) :=
    countable_iInter_mem.mpr fun d =>
      (fiber_dichotomy f d.val hf (bp _)).resolve_left (fun bad => hn ⟨d.val,bad⟩)
  have ne := (dense_of_mem_residual h).nonempty
  obtain ⟨x,hx⟩ := ne
  exact (mem_iInter.mp hx ⟨f x,mem_range_self x⟩) rfl

/-- For the whole countable color family, one bank of dense open tests
implies every generic fixed value. -/
theorem common_color_bank {ι J : Type*} [Countable ι] [Countable J]
    {T : J → Type*} (f : ∀ j, Array ι → T j)
    (hcount : ∀ j, (range (f j)).Countable)
    (hf : ∀ j x y, (∀ a, rowRange x a = rowRange y a) → f j x = f j y)
    (bp : ∀ j d, BaireMeasurableSet {x | f j x = d}) :
    ∃ (d : ∀ j, T j) (W : ℕ → Set (Array ι)),
      (∀ n, IsOpen (W n) ∧ Dense (W n)) ∧
      ∀ x, (∀ n, x ∈ W n) → ∀ j, f j x = d j := by
  choose d hd using fun j => generic_color (f j) (hcount j) (hf j) (bp j)
  have both : (⋂ j, {x | f j x = d j}) ∈ residual (Array ι) := countable_iInter_mem.mpr hd
  obtain ⟨G,hs,gd,den⟩ := mem_residual.mp both
  obtain ⟨W,hW,eq⟩ := isGδ_iff_eq_iInter_nat.mp gd
  refine ⟨d,W,fun n => ⟨hW n,? _⟩,?_⟩
  · apply den.mono
    rw [eq]
    exact iInter_subset _ _
  · intro x hx j
    have hxG : x ∈ G := by rw [eq]; exact mem_iInter.mpr hx
    exact (mem_iInter.mp (hs hxG)) j

end IU311OrderedWindows

#print axioms IU311OrderedWindows.swaps_transitive
#print axioms IU311OrderedWindows.generic_color
#print axioms IU311OrderedWindows.common_color_bank
namespace IU311OrderedWindows

open InvariantsUniversality.GregoryCollapse

/-- The same countable array read on the actual flat Gregory carrier. -/
def flattenHomeo {ι : Type*} (e : ℕ ≃ ι × ℕ) : ValueList ≃ₜ Array ι where
  toEquiv :=
    ⟨fun z i => z (e.symm i), fun x k => x (e k),
      fun z => funext fun k => congrArg z (e.symm_apply_apply k),
      fun x => funext fun i => congrArg x (e.apply_symm_apply i)⟩
  continuous_toFun := continuous_pi fun i => continuous_apply (e.symm i)
  continuous_invFun := continuous_pi fun k => continuous_apply (e k)

def physicalTail {ι : Type*} (e : ℕ ≃ ι × ℕ) (b : ℕ) (z : ValueList) : Array ι :=
  flattenHomeo e (fun k => z (b+k))

theorem physicalTail_range {ι : Type*} (e : ℕ ≃ ι × ℕ) (b : ℕ)
    (z : ValueList) (a : ι) :
    rowRange (physicalTail e b z) a =
      z '' {k | b ≤ k ∧ (e (k-b)).1=a} := by
  ext y
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨b + e.symm (a,n), ⟨Nat.le_add_right _ _,?_⟩,hn⟩
    simp
  · rintro ⟨k,⟨bk,ek⟩,hz⟩
    refine ⟨(e (k-b)).2,?_⟩
    change z (b + e.symm (a,(e (k-b)).2)) = y
    have e' : (a,(e (k-b)).2) = e (k-b) := Prod.ext ek.symm rfl
    rw [e',e.symm_apply_apply, Nat.add_sub_of_le bk]
    exact hz

theorem schedule_cofinal {ι : Type*} (e : ℕ ≃ ι × ℕ) (b : ℕ) :
    ∀ a n, ∃ k, n ≤ k ∧ (e (k-b)).1 = a := by
  intro a n
  let f (u : ℕ) := e.symm (a,u)
  have inj : Injective f := fun i j h => (Prod.mk.inj (e.symm.injective h)).2
  have inf : (range f).Infinite := Set.infinite_range_of_injective inj
  have big : ∃ i, n ≤ f i := by
    by_contra h
    apply inf
    apply (Set.finite_Iio n).subset
    rintro _ ⟨i,rfl⟩
    exact lt_of_not_ge (fun hi => h ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := big
  refine ⟨b + f i,le_trans hi (Nat.le_add_left _ _),?_⟩
  dsimp [f]
  simp

theorem physicalTail_openQuotient {ι : Type*} (e : ℕ ≃ ι × ℕ) (b : ℕ) :
    IsOpenQuotientMap (physicalTail e b) := by
  have eq : physicalTail e b =
      (flattenHomeo e) ∘ Prod.snd ∘ (actualArrayPrefixHomeo b).symm := rfl
  rw [eq]
  exact (flattenHomeo e).isOpenQuotientMap.comp
    ((isOpenQuotientMap_snd : IsOpenQuotientMap (Prod.snd : (Fin b → Cantor) × ValueList → ValueList)).comp
      (actualArrayPrefixHomeo b).symm.isOpenQuotientMap)

/-- One ordinary dense-open bank for all actual flat charts at once,
even when their sets of occupied columns and prefix lengths differ. -/
theorem physical_color_bank {P : Type*} [Countable P]
    {ι T : P → Type*} (e : ∀ p, ℕ ≃ ι p × ℕ) (b : P → ℕ)
    (f : ∀ p, Array (ι p) → T p)
    (hcount : ∀ p, (range (f p)).Countable)
    (hf : ∀ p x y, (∀ a, rowRange x a = rowRange y a) → f p x = f p y)
    (bp : ∀ p d, BaireMeasurableSet {x | f p x = d}) :
    ∃ (d : ∀ p, T p) (W : ℕ → Set ValueList),
      (∀ n, IsOpen (W n) ∧ Dense (W n)) ∧
      ∀ z, (∀ n, z ∈ W n) → ∀ p, f p (physicalTail (e p) (b p) z) = d p := by
  let cPair (p : P) : Countable (ι p × ℕ) := Countable.of_equiv ℕ (e p)
  let cTag (p : P) : Countable (ι p) :=
    Function.Injective.countable (f := fun a : ι p => (a, (0 : ℕ))) (fun _ _ h => (Prod.mk.inj h).1)
  have one (p : P) : ∃ d, {x | f p x = d} ∈ residual (Array (ι p)) :=
    generic_color (f p) (hcount p) (hf p) (bp p)
  choose d hd using one
  have c : (⋂ p, {z : ValueList | f p (physicalTail (e p) (b p) z) = d p}) ∈ residual ValueList :=
    countable_iInter_mem.mpr fun p =>
      residual_preimage_of_openQuotientMap (physicalTail_openQuotient (e p) (b p)) (hd p)
  obtain ⟨G,hG,gd,den⟩ := mem_residual.mp c
  obtain ⟨W,hW,eq⟩ := isGδ_iff_eq_iInter_nat.mp gd
  refine ⟨d,W,fun n => ⟨hW n,?_⟩,?_⟩
  · apply den.mono
    rw [eq]
    exact iInter_subset _ _
  · intro z hz p
    have h : z ∈ G := by rw [eq]; exact mem_iInter.mpr hz
    exact mem_iInter.mp (hG h) p

end IU311OrderedWindows

#print axioms IU311OrderedWindows.physicalTail_range
#print axioms IU311OrderedWindows.schedule_cofinal
#print axioms IU311OrderedWindows.physical_color_bank
namespace IU311OrderedWindows

open InvariantsUniversality.GregoryCollapse IU311FiniteSymbols IU311MarkedBank

/-- Countably many physical chart colors are fixed on one constructed bank,
not on one independently selected copy per chart. The later finite input
family and its particular reserved marked prefix are unrestricted. -/
theorem same_bank_colors {P : Type*} [Countable P]
    {ι T : P → Type*} (e : ∀ p, ℕ ≃ ι p × ℕ) (b : P → ℕ)
    (f : ∀ p, Array (ι p) → T p) (hcount : ∀ p, (range (f p)).Countable)
    (hf : ∀ p x y, (∀ a, rowRange x a = rowRange y a) → f p x = f p y)
    (bp : ∀ p d, BaireMeasurableSet {x | f p x = d}) :
    ∃ (U : ℕ → Set ValueList) (B : ActualThreeColumnBank U) (d : ∀ p, T p),
      (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧
      ∀ (p : P) (α : Type*) (r : ℕ) (S : α → Set Cantor)
        (_ : ∀ a, (S a).Countable)
        (A : ι p → Set α) (_ : ∀ i, A i ∈ range (meetColumn S))
        (_ : ∀ i, (A i).Nonempty) (_ : Injective A)
        (q : Collared B) (_ : q.val.width = b p)
        (_ : ∀ k : Fin q.val.width, q.val.read k ∈ range (B.point r))
        (x : Array (ι p)),
        (∀ i, rowRange x i = columnSupply B r S (A i)) → f p x = d p := by
  obtain ⟨d,U,good,read⟩ := physical_color_bank e b f hcount hf bp
  obtain ⟨B⟩ := actual_threeColumn_bank_exists U good
  refine ⟨U,B,d,good,?_⟩
  intro p α r S hs A hA hn inj q width mark x hx
  let cPair : Countable (ι p × ℕ) := Countable.of_equiv ℕ (e p)
  let cTag : Countable (ι p) :=
    Function.Injective.countable (f := fun a : ι p => (a, (0 : ℕ))) (fun _ _ h => (Prod.mk.inj h).1)
  let σ (k : ℕ) := (e p (k-b p)).1
  obtain ⟨z,_,_,zu,ranges⟩ := actual_marked_enumeration B r S hs A hA hn inj σ
    (schedule_cofinal (e p) (b p)) q mark
  have eq i : rowRange x i = rowRange (physicalTail (e p) (b p) z) i := by
    rw [physicalTail_range,hx i,← ranges i,width]
  exact (hf p x _ eq).trans (read z zu p)

end IU311OrderedWindows

#print axioms IU311OrderedWindows.same_bank_colors
