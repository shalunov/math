import IU1083PairNames

/-! Fixed instances for the two ordinal decision formulas and for
compression. They include the actual check-name and atomic membership
predicates, through the retained public formula builders. -/
noncomputable section
namespace IU1083.FO.OrdinalTests
open IU1082 IUActualGroundForcing ZFSet Represented RandomOrdinal.Formula
variable {n : ℕ}

theorem valid (C F : Fin n) :
    Represented (fun M e => CheckFormula.Valid M (e C) (e F)) := by
  have l : Lookup (fun e => [e F,e C]) 2 := by
    intro i hi
    obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨F,fun _ => rfl⟩
    · exact ⟨C,fun _ => rfl⟩
  exact Represented.formula
    (Membership.validGraph (Membership.bound 0) (Membership.bound 1) 2) (by decide) l

theorem atomic (C O p σ τ : Fin n) :
    Represented (fun M e => DecisionFormula.Member M (e C) (e O) (e p) (e σ) (e τ)) := by
  have l : Lookup (fun e => [e τ,e σ,e p,e O,e C]) 5 := by
    intro i hi
    obtain rfl|rfl|rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    · exact ⟨τ,fun _ => rfl⟩
    · exact ⟨σ,fun _ => rfl⟩
    · exact ⟨p,fun _ => rfl⟩
    · exact ⟨O,fun _ => rfl⟩
    · exact ⟨C,fun _ => rfl⟩
  exact Represented.formula (Membership.forcesMem (Membership.bound 0) (Membership.bound 1)
    (Membership.bound 2) (Membership.bound 3) (Membership.bound 4) 5) (by decide) l

theorem double_pair (i j k l : Fin n) :
    Represented (fun _ e => pair (pair (e i) (e j)) (e k) ∈ e l) := by
  have h : Represented (fun M e => ∃ u ∈ M, u = pair (e i) (e j) ∧ pair u (e k) ∈ e l) := by
    apply Represented.some
    apply both
    · apply pairEq
    · apply pairMem
  exact h.change fun _ b _ he => ⟨fun ⟨_,_,rfl,p⟩ => p,fun p =>
    ⟨_,b.pair (he i) (he j),rfl,p⟩⟩

theorem test_def (C O τ x i p : Fin n) :
    Represented (fun M e => RandomOrdinal.Formula.test M (e C) (e O) (e τ) (e x) (e i) (e p)) := by
  unfold RandomOrdinal.Formula.test
  apply existsIn
  apply both
  · apply pairMem
  apply Represented.some
  apply both
  · apply valid
  apply Represented.some
  apply both
  · apply double_pair
  · apply atomic

theorem other_def (C O a τ x i p : Fin n) :
    Represented (fun M e => other M (e C) (e O) (e a) (e τ) (e x) (e i) (e p)) := by
  unfold other
  apply existsIn
  apply both
  · apply no
    apply equal
  · apply test_def

theorem clear_def (C O a τ x i p : Fin n) :
    Represented (fun M e => clear M (e C) (e O) (e a) (e τ) (e x) (e i) (e p)) := by
  unfold clear
  apply allIn
  apply arr
  · apply pairMem
  apply no
  apply other_def

theorem decide_mem : ∀ᶠ M in finiteZFC, ∀ C ∈ M, ∀ O ∈ M, ∀ a ∈ M, ∀ τ ∈ M,
    ∀ x ∈ M, ∀ i ∈ M, C.sep (decision M C O a τ x i) ∈ M := by
  have h := (other_def (n := 7) 6 5 4 3 2 1 0).either (clear_def 6 5 4 3 2 1 0)
  filter_upwards [h.sep] with M k C hc O ho a ha τ ht x hx i hi
  exact k _ ((((((nilIn.push hc).push ho).push ha).push ht).push hx).push hi) _ hc

theorem sepDecision : ∀ᶠ M in finiteZFC, ∀ C ∈ M, ∀ O ∈ M, ∀ a ∈ M, ∀ τ ∈ M,
    ∀ x ∈ M, ∀ i ∈ M, DecisionFormula.Separate M C (decision M C O a τ x i) := by
  filter_upwards [decide_mem] with M h C hc O ho a ha τ ht x hx i hi
  exact ⟨_,h _ hc _ ho _ ha _ ht _ hx _ hi,fun _ _ => mem_sep⟩

theorem sepEntry : ∀ᶠ M in finiteZFC, ∀ C ∈ M, ∀ O ∈ M, ∀ D ∈ M, ∀ a ∈ M, ∀ τ ∈ M,
    DecisionFormula.Separate M (prod a ZFSet.omega)
      (RandomOrdinal.Formula.entry M C O ZFSet.omega D a τ) := by
  have h : Represented (fun M (e : Env 7) =>
      RandomOrdinal.Formula.entry M (e 6) (e 5) (e 4) (e 3) (e 2) (e 1) (e 0)) := by
    unfold RandomOrdinal.Formula.entry
    apply existsIn
    apply existsIn
    apply both
    · apply pairEq
    apply existsIn
    apply existsIn
    apply both
    · apply double_pair
    apply both
    · apply test_def
    · apply clear_def
  filter_upwards [basic,ground,h.sep] with M b g k C hc O ho D hd a ha τ ht
  have u := (((((nilIn.push hc).push ho).push b.infinity).push hd).push ha).push ht
  exact ⟨_,k _ u _ (g.prod ha b.infinity),fun _ _ => mem_sep⟩

theorem compress : ∀ᶠ M in finiteZFC, words ∈ M → order ∈ M → ∀ J ∈ M, ∀ a ∈ M,
    ∀ b ∈ M, ∀ τ ∈ M, Size.compressed M J a b τ ∈ M := by
  have h : Represented (fun M (e : Env 8) =>
      ∃ i ∈ e 2, ∃ p ∈ e 3, pair (pair i p) (e 1) ∈ e 4 ∧
        RandomOrdinal.Formula.test M (e 3) (e 5) (e 6) (e 0) i p ∧
        clear M (e 3) (e 5) (e 7) (e 6) (e 0) i p) := by
    apply existsIn
    apply existsIn
    apply both
    · apply double_pair
    apply both
    · apply test_def
    · apply clear_def
  filter_upwards [h.pairs] with M k hw ho J hj a ha b hb τ ht
  exact k _ ((((((nilIn.push ha).push ht).push ho).push hj).push hw).push hb) _ ha _ hb

end IU1083.FO.OrdinalTests
