import IU13BEndpoints

/-! A stage constructed from the transitive fragment. The context used
for preliminary membership proofs has empty carrier. Neither generic nor
condition is ever postulated for it. Both nonempty orders used in the
conclusion are constructed in the proof. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


theorem context_exists (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (U : SequenceFragment M) : Nonempty (InternalForcing M) := by
  have h : (∅ : Z) ∈ M := by simpa [digit] using down U.omega_mem (mem_omegaSet 0)
  exact ⟨⟨down,∅,∅,h,h,fun _ m => (notMem_empty _ m).elim,
    fun p => (notMem_empty _ p.property).elim,fun {_ _ _} m _ => (notMem_empty _ m).elim⟩⟩

theorem stage_factor (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (B : ModelsGround M) (U : SequenceFragment M) (sep : Separates M) (rep : Replaces M) :
    Enumerated M endpoints ∧ lengths ∈ M ∧ prefixes ∈ M ∧ grid ∈ M ∧
    ∃ (P : InternalForcing M) (A : Assigned P) (V : ModelsRead M)
      (hc : carrier number (stock A B U V) ∈ M) (ho : order number (stock A B U V) ∈ M),
    let Q := poset number P hc ho
    (∃ e : P.Conditions, e.val = endpoints ∧ ∀ p : P.Conditions, P.le p e) ∧
    (∀ K : Set P.Conditions, Generic P K → ∀ x : Z, x ⊆ omegaSet →
      (x ∈ extension P K ↔ x ∈ M)) ∧
    (∀ G : Set Q.Conditions, Generic Q G →
      let K := project P (liftFilter G)
      Generic P K ∧ combineFilter K (imageFilter (liftFilter G)) = G ∧
      ∃ F, Align P K F ∧
        ∃ (m : seconds (extension P K) ∈ extension P K)
          (n : comparisons (extension P K) F ∈ extension P K),
        Generic (quotient (extension_transitive P K) m n)
          (encoded (extension_transitive P K) m n (imageFilter (liftFilter G)))) ∧
    ∃ c ∈ M, ∃ o ∈ M, HereditaryName P c ∧ HereditaryName P o ∧
      ∀ K : Set P.Conditions, Generic P K →
        (∃ F, Align P K F) ∧ ∀ F, Align P K F →
        val P K c = seconds (extension P K) ∧ val P K o = comparisons (extension P K) F ∧
        ∃ (m : seconds (extension P K) ∈ extension P K)
          (n : comparisons (extension P K) F ∈ extension P K),
        let R₂ := quotient (extension_transitive P K) m n
        (∀ J : Set R₂.Conditions, Generic R₂ J →
          let G : Set Q.Conditions := combineFilter K (decoded J)
          Generic Q G ∧ project P (liftFilter G) = K ∧
            encoded (extension_transitive P K) m n (imageFilter (liftFilter G)) = J) ∧
        (∀ Y ∈ extension P K, Anti (extension P K) F Y → Predense (extension P K) F Y →
          Y ∈ M ∧ ∃ v : ℕ → Second,
            range (sndCode ∘ v) = Y ∧ seqCode (sndCode ∘ v) ∈ M ∧ tape (serial v) ∈ M ∧
            (∀ w, serial w = serial v → w = v) ∧
            ∃ a, Carries P K a ∧ Covers a Y ∧ Safe M a Y ∧
              ∀ J : Set P.Conditions, Generic P J → Carries P J a →
                ∀ L, Align P J L →
                  Y ∈ extension P J ∧ Anti (extension P J) L Y ∧ Predense (extension P J) L Y) := by
  obtain ⟨T⟩ := context_exists down U
  have l := enum_endpoints ⟨M,T,B,U⟩ sep rep
  obtain ⟨i,j,k⟩ := all_tables ⟨M,T,B,U⟩ sep rep
  have D := decision_clauses (P := T) B sep
  have V := read_clauses (P := T) B sep
  have H := cut_clauses (P := T) B sep
  obtain ⟨P,A,e,_,w⟩ := assignment_order_preserves down B U l (poset_clauses (P := T) B sep) D
  obtain ⟨hc,ho⟩ := Arith.sets A B U V sep rep (finite_clause (P := T) B sep)
    (collect_clause (P := T) B sep) (compare_clause (P := T) B sep)
  obtain ⟨c,mc,o,mo,u,v,z⟩ := named_second A B U V D sep hc ho
  have members (K : Set P.Conditions) (h : Generic P K) (F : C → C) (f : Align P K F) :
      seconds (extension P K) ∈ extension P K ∧ comparisons (extension P K) F ∈ extension P K :=
    ⟨(mem_extension P K _).mpr ⟨_,mc,u,(z K h F f).1.symm⟩,
      (mem_extension P K _).mpr ⟨_,mo,v,(z K h F f).2.symm⟩⟩
  refine ⟨l,i,j,k,P,A,V,hc,ho,e,w,?_,c,mc,o,mo,u,v,?_⟩
  · intro G hg
    have kg := project_generic H hg
    have f : Align P (project P (liftFilter G)) (g (generic_meets B H U.omega_mem hg).stream) :=
      projected_graph H hg
    obtain ⟨m,n⟩ := members _ kg _ f
    exact ⟨kg,restore_triple H hg,_,f,m,n,encoded_generic (second_generic H D sep hg)⟩
  · intro K hg
    obtain ⟨F,_,_,f,_⟩ := first_generic P A B U V hg
    refine ⟨⟨_,f⟩,fun L u => ?_⟩
    obtain ⟨m,n⟩ := members K hg L u
    exact ⟨(z _ hg _ u).1,(z _ hg _ u).2,m,n,
      fun J hj => ⟨reassemble D sep hg u hj,projection_left D hg u hj,projection_right D hg u J⟩,
      fun _ hy a p => maximal hc ho D sep rep hg u hy a p⟩

end IU13B.Factor
