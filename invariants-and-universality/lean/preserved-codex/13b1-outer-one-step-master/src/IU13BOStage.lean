import IU13BOProjection

/-! Application to the original constructed stage and to actual larger
generic extensions in the supplied transitive-set semantics. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}

theorem extension_predense (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (sep : Separates M) (rep : Replaces M) (hg : Generic P K) (u : Align P K F)
    {Y : Z} (hy : Y ∈ extension P K) (anti : Anti (extension P K) F Y)
    (pred : Predense (extension P K) F Y) :
    ∃ a, Carries P K a ∧ Covers a Y ∧
      ∀ (W : Z) (Q : InternalForcing W), M ⊆ W → CheckFragment W →
        ∀ G, Generic Q G → ∀ L, Respects L a → Predense (extension Q G) L Y := by
  obtain ⟨_,a,_,_,ka,cov,_,_,t⟩ := enlarged A B U sep rep hg u hy anti pred
  exact ⟨a,ka,cov,fun _ Q sub b _ l => t _ fun _ h => ground_subset_extension Q b l (sub h)⟩

theorem one_step_master [Countable ↥M]
    (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (B : ModelsGround M) (U : SequenceFragment M) (sep : Separates M) (rep : Replaces M) :
    ∃ (P : InternalForcing M) (A : Assigned P) (V : ModelsRead M)
      (hc : carrier number (stock A B U V) ∈ M) (ho : order number (stock A B U V) ∈ M),
    (∃ t : P.Conditions, t.val = endpoints ∧ ∀ p : P.Conditions, P.le p t) ∧
    (∀ K : Set P.Conditions, Generic P K → ∀ x : Z, x ⊆ omegaSet →
      (x ∈ extension P K ↔ x ∈ M)) ∧
    (∀ K : Set P.Conditions, Generic P K → ∀ F, Align P K F →
      ∀ Y ∈ extension P K, Anti (extension P K) F Y → Predense (extension P K) F Y →
        ∃ a, Carries P K a ∧ Covers a Y ∧ Wide a Y) ∧
    (∀ p ∈ (stock A B U V).pool, ∃ q : R, q.Ext p ∧ q.b = p.b ∧
      (∀ x, q.a.val x ≠ none ↔ tape x ∈ M) ∧ Master M (stock A B U V) q) ∧
    (∀ p : (poset number P hc ho).Conditions, ∃ G, Generic (poset number P hc ho) G ∧ p ∈ G) := by
  obtain ⟨_,_,_,_,P,A,V,hc,ho,top,closed,_,_⟩ := stage_factor down B U sep rep
  refine ⟨P,A,V,hc,ho,top,closed,?_,?_,fun p => generic_through p⟩
  · intro K hg F u Y hy anti pred
    obtain ⟨_,a,_,_,k,h,_,w,_⟩ := enlarged A B U sep rep hg u hy anti pred
    exact ⟨a,k,h,w⟩
  · intro p hp
    obtain ⟨q,e,s,d,m,_⟩ := master_through hc ho sep rep p hp
    exact ⟨q,e,s,d,m⟩

end IU13B.Outer
