import SubsetTruth1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {A n k T σ : ZFSet.{u}}

def MeetsRight (Q : InternalForcing M) (q r : Q.Conditions) : Prop :=
  ∃ u : Q.Conditions, Q.le u q ∧ Q.le u r

def PositiveNet (J : IsProduct P Q R) (T n k : ZFSet.{u}) (p : P.Conditions)
    (S : Set Q.Conditions) :=
  (∀ r ∈ S, pair n (J.pack p r).val ∈ T) ∧
    ∀ u : P.Conditions, P.le u p → ∀ q : Q.Conditions,
      Width M q.val k → pair n (J.pack u q).val ∈ T → ∃ r ∈ S, MeetsRight Q q r

include B in
theorem finite_condition_set (S : Set Q.Conditions) (hs : S.Finite) :
    ∃ E ∈ M, E ⊆ Q.carrier ∧ ∀ x, x ∈ E ↔ ∃ q ∈ S, q.val = x := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅,B.transitive B.nat omega_zero,fun _ h => (notMem_empty _ h).elim,
      fun _ => ⟨fun h => (notMem_empty _ h).elim,fun ⟨_,a,_⟩ => a.elim⟩⟩
  | @insert q S _ _ ih =>
    obtain ⟨E,m,s,e⟩ := ih
    refine ⟨insert q.val E,insert_in B.space (Q.down Q.carrier_mem q.property) m,?_,?_⟩
    · exact fun _ h => (mem_insert_iff.mp h).elim (fun a => a.symm ▸ q.property) (fun a => s a)
    intro x
    rw [mem_insert_iff,e]
    simp [eq_comm]

include B J in
theorem net_dense (h : Entries R omega σ T) (w : IsCohen M A omega Q)
    (p : P.Conditions) (n) (hk : k ∈ omega) :
    ∃ u : P.Conditions, P.le u p ∧ ∃ S : Set Q.Conditions, S.Finite ∧ PositiveNet J T n k u S := by
  by_contra bad
  have more (m : ℕ) : ∃ u : P.Conditions, P.le u p ∧ ∃ S : Set Q.Conditions,
      S.Finite ∧ S.ncard = m ∧
      (∀ r ∈ S, Width M r.val k ∧ pair n (J.pack u r).val ∈ T) ∧
      ∀ r ∈ S, ∀ s ∈ S, r ≠ s → ¬ MeetsRight Q r s := by
    induction m with
    | zero => exact ⟨p,P.refl _,∅,Set.finite_empty,Set.ncard_empty _,
        fun _ a => a.elim,fun _ a => a.elim⟩
    | succ m ih =>
      obtain ⟨u,l,S,f,c,d,e⟩ := ih
      have hit : ∃ t : P.Conditions, P.le t u ∧ ∃ q : Q.Conditions, Width M q.val k ∧
          pair n (J.pack t q).val ∈ T ∧ ∀ r ∈ S, ¬ MeetsRight Q q r := by
        by_contra k
        apply bad
        refine ⟨u,l,S,f,fun _ a => (d _ a).2,fun t a q b m => ?_⟩
        by_contra z
        exact k ⟨t,a,q,b,m,fun r hr v => z ⟨r,hr,v⟩⟩
      obtain ⟨t,a,q,b,m,v⟩ := hit
      have ne : q ∉ S := fun x => v q x ⟨q,Q.refl q,Q.refl q⟩
      refine ⟨t,P.trans (p := t) (q := u) (r := p) a l,insert q S,f.insert _,
        (Set.ncard_insert_of_notMem ne f).trans (congrArg Nat.succ c),?_,?_⟩
      · intro r hr
        rcases Set.mem_insert_iff.mp hr with rfl|hr
        · exact ⟨b,m⟩
        exact ⟨(d _ hr).1,h.down (p := J.pack u r) (q := J.pack t r)
          ((J.order _ _ _ _).mpr ⟨a,Q.refl _⟩) (d _ hr).2⟩
      intro r hr s hs i
      rcases Set.mem_insert_iff.mp hr with eq|hr1 <;> rcases Set.mem_insert_iff.mp hs with eq2|hs1
      · exact (i (eq.trans eq2.symm)).elim
      · subst r; exact v _ hs1
      · subst s; exact fun ⟨z,g,h⟩ => v _ hr1 ⟨z,h,g⟩
      exact e _ hr1 _ hs1 i
  obtain ⟨u,_,S,f,c,d,e⟩ := more (clashBound (k : Set ZFSet.{u}).ncard + 1)
  have bound := cohen_width_bound B w hk S id f (fun i j => (d i j).1)
    (fun i j r s z t a b => e i j r s z ⟨t,a,b⟩)
  rw [c] at bound
  exact Nat.not_succ_le_self _ bound

end IU1634.Internal
