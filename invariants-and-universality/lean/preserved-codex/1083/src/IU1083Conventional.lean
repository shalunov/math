import IU1083Boundary

/-! The closed theory expresses exactly the finite-fragment filter.
This also checks the converse for the fixed axioms, so a consequence
established with the closed list transfers back to finite preservation. -/
noncomputable section
namespace IU1083.FO.Sentences
open IU1082 IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

theorem axioms_hold : ∀ᶠ M in finiteZFC, Satisfies M axioms := by
  filter_upwards [basic,models,(Represented.member (n := 2) 0 1).sep] with M b g s a ha
  have e := axioms_closed a ha
  let P := emptyOrder b.trans b.empty
  simp only [axioms,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · apply (pure_iff P _ e.1 e.2).mpr
    change ∃ a ∈ M, (∃ x ∈ a, Empty M x) ∧ ∀ x ∈ a, ∃ y ∈ a, Succ M x y
    exact ⟨_,b.infinity,⟨_,omega_zero,(empty_iff b.trans b.empty).mpr rfl⟩,
      fun x hx => ⟨_,omega_succ hx,fun _ _ => mem_insert_iff⟩⟩
  · apply (pure_iff P _ e.1 e.2).mpr
    change ∀ a ∈ M, ∃ v ∈ M, ∀ z ∈ M, z ∈ v ↔ z ∈ a ∧ NatOrd M z
    intro a h
    refine ⟨_,s _ (nilIn.push b.infinity) _ h,fun z hz => ?_⟩
    exact mem_sep.trans (and_congr_right fun _ => (nat_iff b.trans hz).symm)
  · exact g .pairing
  · exact g .unions
  · exact g .power
  · apply (pure_iff P _ e.1 e.2).mpr
    intro x hx
    obtain ⟨y,hy,o,f,hf,r⟩ := b.choice _ hx
    have ek (i j : Z) :
        (∃ z ∈ f, BaseFormula.Ordered M i j z) ↔ pair i j ∈ f := by
      constructor
      · rintro ⟨z,hz,d⟩
        exact (BaseFormula.ordered_iff P (P.down hf hz)).mp d ▸ hz
      · intro h
        exact ⟨_,h,(BaseFormula.ordered_iff P (P.down hf h)).mpr rfl⟩
    refine ⟨y,hy,ord_iff.mpr o,f,hf,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,t⟩ := r.onto i hi
      exact ⟨j,hj,(ek i j).mpr t⟩
    · intro i hi j hj z hz t k
      exact r.single i hi j hj z hz ((ek i z).mp t) ((ek j z).mp k)

theorem theory_holds (L : List Instance) :
    ∀ᶠ M in finiteZFC, Satisfies M (theory L) := by
  filter_upwards [basic,axioms_hold,gather L instance_holds] with M b a h f hf
  rcases List.mem_append.mp hf with t|t
  · exact a _ t
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp t
  exact (sentence_agrees b.trans s).mpr (h s hs)

theorem conventional_iff {p : Z → Prop} :
    (∀ᶠ M in finiteZFC, p M) ↔
      ∃ L : List Instance, Closed (theory L) ∧
        ∀ M : Z, M.IsTransitive → Satisfies M (theory L) → p M := by
  refine ⟨finite_sentences,?_⟩
  rintro ⟨L,_,h⟩
  filter_upwards [basic,theory_holds L] with M b k
  exact h M b.trans k

theorem full_satisfies {M : Z} (h : FullZFC M) (L : List Instance) :
    Satisfies M (theory L) := full_use h (theory_holds L)

end IU1083.FO.Sentences
