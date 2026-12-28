import ThreeNamedEndings1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M)
    {a b c t O H τ r : ZFSet.{u}} {D : FirstStages M a c t}
    {P : Plain M a b c} {C : Comparison P O H} {A : Continuation C τ r}

structure NamedWorlds (B : Ground M l) (D : FirstStages M a c t) (A : Continuation C τ r)
    (J : Set D.full.Conditions) (G : Set A.full.Conditions) (I : Set C.full.Conditions)
    (K : Set P.full.Conditions) : Prop where
  first : NamedFirst B D b J
  comparisons : ComparisonModels B A G I K
  overGraph : AddDelta (extension C.graph (restrictFilter C.graph G)) (prod b omega) P.add
  overLock : AddDelta (extension P.locked (P.last.right K)) (prod b omega) P.add
  outcomes : FourWorlds M (extension D.full J) (extension A.full G) (extension C.full I)
    (extension P.full K) a b c

include W in
theorem named_worlds (v : Levels M l a b c t) (h : NamedEndings A)
    {J G I K} (j : Generic D.full J) (sync : Synchronized A G I K) :
    NamedWorlds B D A J G I K := by
  have p := named_first B W v D j
  have q := comparison_models B W v h.toPrintedEndings sync
  obtain ⟨s,w⟩ := comparison_deltas B v q
  obtain ⟨i,k,r,f⟩ := p.finalSize
  exact ⟨p,q,s,w,⟨p.m3,i,k,r,f,p.transfer.universal p.includes⟩,
    compare_models B q.positiveModel q.cohenModel q.plainModel⟩

include W in
/-- The forcing version has no external countability assumption. Both
comparison host names and both size witnesses in each ending work for
all generics on their respective orders. -/
theorem uni_lmsw56_named_forcing :
    ∃ a b c t, Levels M l a b c t ∧
    ∃ D : FirstStages M a c t, (∀ J, Generic D.full J → NamedFirst B D b J) ∧
    ∃ P : Plain M a b c, ∃ O H X F L, ∃ C : Comparison P O H, SignedStage C X F L ∧
    ∃ τ r, ∃ A : Continuation C τ r, NamedEndings A ∧
      ∀ J G I K, Generic D.full J → Synchronized A G I K → NamedWorlds B D A J G I K := by
  obtain ⟨_,_,_,_,v,⟨D,_⟩,_,_,_,_,_,_,C,s,_,_,A,h⟩ := uni_lmsw56_forcing B
  have n := named_endings B W v h
  exact ⟨_,_,_,_,v,D,fun _ j => named_first B W v D j,_,_,_,_,_,_,C,s,_,_,A,n,
    fun _ _ _ _ j g => named_worlds B W v n j g⟩

include W in
/-- The two clauses of uni:lmsw56 in actual ordinary generic extensions.
Countability is used to realize the four filters, never to compare sizes
of objects in one of the models. -/
theorem uni_lmsw56_named_models [Countable ↥M] :
    ∃ a b c t, Levels M l a b c t ∧
    ∃ D : FirstStages M a c t, ∃ P : Plain M a b c, ∃ O H X F L,
    ∃ C : Comparison P O H, SignedStage C X F L ∧
    ∃ τ r, ∃ A : Continuation C τ r, NamedEndings A ∧
      ∃ J G I K, NamedWorlds B D A J G I K := by
  obtain ⟨_,_,_,_,v,D,_,_,_,_,_,_,_,C,s,_,_,A,n,h⟩ := uni_lmsw56_named_forcing B W
  obtain ⟨J,j⟩ := m3_sample B v D
  obtain ⟨G,I,K,e⟩ := simultaneous B v s A
  exact ⟨_,_,_,_,v,D,_,_,_,_,_,_,C,s,_,_,A,n,J,G,I,K,h J G I K j e⟩

/-- Model-relative form using the same transitive-ground input as the
original models theorem. No conversion from syntactic consistency. -/
theorem uni_lmsw56_named_relative (h : HasGCHGround.{u}) :
    ∃ M l a b c t M₂ M₃ N L T : ZFSet.{u},
      Ground M l ∧ TransitiveZFC M ∧ Levels M l a b c t ∧
      OrdinaryWorld M M₂ ∧ NoNewOrdinalSequences M M₂ ∧ M₂ ⊆ M₃ ∧
      FourTransfer M₂ M₃ c ∧ FourWorlds M M₃ N L T a b c := by
  obtain ⟨M,l,m,B,W⟩ := h
  let _ : Countable ↥M := m
  obtain ⟨_,_,_,_,v,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := uni_lmsw56_named_models B W
  exact ⟨M,l,_,_,_,_,_,_,_,_,_,B,W,v,q.first.m2,q.first.sequences,
    q.first.includes,q.first.transfer,q.outcomes⟩

end IU1634.Internal
