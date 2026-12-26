import IU1083Instances

/-! All twelve public ground clauses on the same transitive set, using
fixed separation and collection instances before choosing any order. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open Represented (separate_eval replace_eval)
open Sentences (emptyOrder)
variable {M : Z}

theorem Basic.empty (b : Basic M) : (∅ : Z) ∈ M := b.trans.mem_trans omega_zero b.infinity

theorem baseFragment : ∀ᶠ M in finiteZFC, BaseFragment M := by
  filter_upwards [basic,separate_eval (n := 2)
    (inProduct (Membership.bound 0) (Membership.bound 1) (Membership.bound 2) 3) (by decide)] with M b s
  let P := emptyOrder b.trans b.empty
  refine ⟨fun x hx y hy => ⟨_,b.pairing _ hx _ hy,(BaseFormula.unordered_iff P
    (b.pairing _ hx _ hy)).mpr rfl⟩,?_,?_,?_⟩
  · intro x hx
    refine ⟨_,b.union _ hx,fun z _ => mem_sUnion.trans ?_⟩
    exact ⟨fun ⟨y,hy,hz⟩ => ⟨y,P.down hx hy,hy,hz⟩,fun ⟨y,_,hy,hz⟩ => ⟨y,hy,hz⟩⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := b.power x hx
    exact ⟨y,hy,fun z hz => (e z hz).trans
      ⟨fun t _ _ h => t h,fun t _ h => t _ (P.down hz h) h⟩⟩
  · intro x hx y hy
    exact s _ ((nilIn.push hx).push hy)

theorem graphs : ∀ᶠ M in finiteZFC, Clause.graphs.code.eval M [] := by
  filter_upwards [replace_eval (n := 1)
    (leastGraph (Membership.bound 0) (Membership.bound 1) (Membership.bound 2) 3) (by decide)] with M k
  intro c hc
  exact k _ (nilIn.push hc)

theorem values : ∀ᶠ M in finiteZFC, Clause.values.code.eval M [] := by
  filter_upwards [replace_eval (n := 1)
    (member (pack (Membership.bound 1) (Membership.bound 2)) (Membership.bound 0) 3) (by decide)] with M k
  intro f hf
  exact k _ (nilIn.push hf)

theorem flipped : ∀ᶠ M in finiteZFC, Clause.flipped.code.eval M [] := by
  filter_upwards [replace_eval (n := 1)
    ((E fun v => both (member (pack (Membership.bound 1) v) (Membership.bound 0))
      (equal (Membership.bound 2) (pack v (Membership.bound 1)))) 3) (by decide)] with M k
  intro f hf
  exact k _ (nilIn.push hf)

theorem domain : ∀ᶠ M in finiteZFC, Clause.domain.code.eval M [] := by
  filter_upwards [replace_eval (n := 0)
    ((E fun v => equal (Membership.bound 0) (pack (Membership.bound 1) v)) 2) (by decide)] with M k
  exact k _ nilIn

theorem certificates : ∀ᶠ M in finiteZFC, Clause.certificates.code.eval M [] := by
  filter_upwards [separate_eval (n := 3)
    (certified (Membership.bound 0) (Membership.bound 1) (Membership.bound 2) (Membership.bound 3) 4) (by decide)] with M k
  intro c hc o ho d hd
  exact k _ (((nilIn.push hc).push ho).push hd)

theorem witnesses : ∀ᶠ M in finiteZFC, Clause.sepWitness.code.eval M [] := by
  filter_upwards [separate_eval (n := 4)
    (decidesWitness (Membership.bound 0) (Membership.bound 1) (Membership.bound 2) (Membership.bound 3) (Membership.bound 4) 5)
      (by decide)] with M k
  intro c hc o ho a ha b hb
  exact k _ ((((nilIn.push hc).push ho).push ha).push hb) c hc

theorem equalities : ∀ᶠ M in finiteZFC, Clause.sepEq.code.eval M [] := by
  filter_upwards [separate_eval (n := 4)
    (decidesEq (Membership.bound 0) (Membership.bound 1) (Membership.bound 2) (Membership.bound 3) (Membership.bound 4) 5)
      (by decide)] with M k
  intro c hc o ho a ha b hb
  exact k _ ((((nilIn.push hc).push ho).push ha).push hb) c hc

theorem tableSep : ∀ᶠ M in finiteZFC, Clause.sepTable.code.eval M [] := by
  filter_upwards [separate_eval (n := 4)
    (table (Membership.bound 0) (Membership.bound 1) (Membership.bound 2) (Membership.bound 3) (Membership.bound 4) 5)
      (by decide)] with M k
  intro s hs c hc o ho f hf b hb
  exact k _ ((((nilIn.push hc).push ho).push hf).push hb) s hs

theorem models : ∀ᶠ M in finiteZFC, ModelsGround M := by
  filter_upwards [basic,baseFragment,graphs,values,flipped,domain,certificates,witnesses,
    equalities,tableSep] with M b B g v f d c w e s clause
  apply (realize_iff (emptyOrder b.trans b.empty) B _ clause.closed).mpr
  cases clause
  · exact B.pairing
  · exact B.unions
  · exact B.power
  · exact B.productSep
  · exact g
  · exact v
  · exact f
  · exact d
  · exact c
  · exact w
  · exact e
  · exact s

theorem ground : ∀ᶠ M in finiteZFC, GroundBase M := by
  filter_upwards [basic,baseFragment] with M b h
  exact groundBase (emptyOrder b.trans b.empty) h

/-- In particular the actual table theorem is now available under
closed conventional instances alone. -/
theorem finite_table :
    ∃ L : List Instance, Sentences.Closed (Sentences.theory L) ∧ ∀ M : Z, M.IsTransitive →
    Sentences.Satisfies M (Sentences.theory L) → ∀ P : InternalForcing M, ∀ τ ∈ M,
    groundMembershipTable P τ ∈ M ∧ groundMembershipTable P τ ⊆ prod P.carrier P.carrier ∧
      ∀ G, Generic P G → ∀ p : P.Conditions,
        p.val ∈ val P G τ ↔ ∃ q ∈ G, pair p.val q.val ∈ groundMembershipTable P τ := by
  apply Sentences.finite_sentences
  filter_upwards [models] with M h P τ hτ
  exact ground_table P h hτ

end IU1083.FO
