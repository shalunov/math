import IU1637Cohen

/-! §16.3.3. Compatibility of finite bit conditions and the nice-name
decomposition on the original forcing order. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU1633
open Cardinal EastonGround
universe u v

/-- A countable positive part and a finite partial assignment of bits
suffice for ccc when agreement allows amalgamation. Neither the index
type of the bits nor the remaining data need be countable. -/
theorem finite_ccc {P A : Type u} {D : Type v} [Preorder P] [Countable D]
    (pos : P → D) (s : P → Finset (A × Bool))
    (ok : ∀ p a b c, (a,b) ∈ s p → (a,c) ∈ s p → b = c)
    (join : ∀ p q, pos p = pos q →
      (∀ a b c, (a,b) ∈ s p → (a,c) ∈ s q → b = c) → SparseNames.Compatible p q) :
    DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible P _) := by
  classical
  let bits (p : P) : IU1637Cohen.Cond ℵ₀ A :=
    ⟨↑(s p), fun {a b c} => ok p a b c, ((s p).finite_toSet.image _).lt_aleph0⟩
  have hcc := IU1637Cohen.chainCondition (X := A) isRegular_aleph0
    (powerlt_aleph0 le_rfl).le
  intro S hS
  apply Order.lt_succ_iff.2
  apply mk_le_aleph0_iff.2
  let f (p : S) := pos p.val
  apply Set.Countable.of_preimage_singleton (f := f)
  intro d
  let T := f ⁻¹' {d}
  let g (p : T) := bits p.val.val
  have unique (p q : T) (h : SparseNames.Compatible (g p) (g q)) : p = q := by
    obtain ⟨r,hrp,hrq⟩ := h
    apply Subtype.ext
    apply Subtype.ext
    by_contra hne
    have he : f p.val = f q.val :=
      (show f p.val = d from p.property).trans (show f q.val = d from q.property).symm
    exact hS _ p.val.property _ q.val.property hne
      (join _ _ he fun _ _ _ hb hc => r.functional (hrp hb) (hrq hc))
  have inj : Function.Injective g := by
    intro p q he
    exact unique p q ⟨g p,le_rfl,he.le⟩
  have hs := hcc (Set.range g) (by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ hne h
    exact hne (congrArg g (unique p q h)))
  rw [mk_range_eq _ inj] at hs
  exact le_aleph0_iff_set_countable.1 (Order.lt_succ_iff.1 hs)

/-- A countable antichain below and predense in any Boolean value.
The empty antichain handles bottom. -/
theorem nice {P : Type u} [Preorder P]
    (hc : DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible P _))
    (b : PosetRO P) :
    ∃ s : Set P, s.Countable ∧ s.Pairwise (fun p q => ¬ SparseNames.Compatible p q) ∧
      b = ⨆ p : s, condition p.val := by
  classical
  let dec (p : P) := p ∈ roSet b ∨ ∀ q ≤ p, q ∉ roSet b
  have hd : SparseNames.DenseBelow dec := by
    intro p
    by_cases h : ∃ q ≤ p, q ∈ roSet b
    · obtain ⟨q,hq,hb⟩ := h
      exact ⟨q,hq,Or.inl hb⟩
    · exact ⟨p,le_rfl,Or.inr fun q hq hb => h ⟨q,hq,hb⟩⟩
  obtain ⟨A,hA,hpair,hmeet⟩ := SparseNames.exists_deciding_antichain dec hd
  let s := A ∩ roSet b
  have hs : s.Pairwise (fun p q => ¬ SparseNames.Compatible p q) :=
    hpair.mono Set.inter_subset_left
  refine ⟨s, le_aleph0_iff_set_countable.1 (Order.lt_succ_iff.1 (hc _ (fun _ hp _ hq => hs hp hq))), hs, ?_⟩
  apply le_antisymm
  · intro p hp
    apply (roSet_iSup _ _).2
    intro q hq
    obtain ⟨r,hr,t,htq,htr⟩ := hmeet q
    have htb : t ∈ roSet b := (b : LowerSet P).lower (htq.trans hq) hp
    have hrb := (hA r hr).resolve_right (fun h => h t htr htb)
    exact ⟨t,htq,⟨r,hr,hrb⟩,(condition_le_iff t _).1 (condition_mono htr)⟩
  · exact iSup_le fun p => (condition_le_iff _ _).2 p.property.2

/-- Countable rows of ground indices with bottom padding. Each member of
the nice name is assigned a stage representing it. All unused pairs,
including the entire array when the Boolean value is bottom, contribute
only bottom. -/
theorem enumerateNice {P C : Type u} [Preorder P]
    (hc : DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible P _))
    (e : ℕ → C → PosetRO P) (pad : ∀ n, ∃ c, e n c = ⊥)
    (rep : ∀ p : P, ∃ n c, e n c = condition p) (b : PosetRO P) :
    ∃ d : ℕ → ℕ → C, b = ⨆ n, ⨆ k, e n (d n k) := by
  classical
  obtain ⟨s,hs,_,hb⟩ := nice hc b
  obtain ⟨slot,hinj⟩ := Set.countable_iff_exists_injective.1 hs
  choose stage code hcode using rep
  have cell (n k : ℕ) : ∃ c, e n c ≤ b ∧
      ∀ p : s, stage p.val = n → slot p = k → e n c = condition p.val := by
    by_cases h : ∃ p : s, stage p.val = n ∧ slot p = k
    · obtain ⟨p,rfl,rfl⟩ := h
      refine ⟨code p.val,(hcode p.val).le.trans ?_,?_⟩
      · rw [hb]
        exact le_iSup (fun q : s => condition q.val) p
      · intro q _ hq
        rw [hinj hq]
        exact hcode p.val
    · obtain ⟨c,hc'⟩ := pad n
      exact ⟨c,hc'.le.trans bot_le,fun p hp hk => (h ⟨p,hp,hk⟩).elim⟩
  choose d hd hw using cell
  refine ⟨d,le_antisymm ?_ (iSup_le fun n => iSup_le (hd n))⟩
  rw [hb]
  refine iSup_le fun p => le_iSup_of_le (stage p.val) (le_iSup_of_le (slot p) ?_)
  exact (hw _ _ p rfl rfl).ge

end IU1633

#print axioms IU1633.finite_ccc
#print axioms IU1633.nice
#print axioms IU1633.enumerateNice
