import IUGregoryActualFiniteNumeralIterationSyntax

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem OmegaStandard.actual_numeral_iteration_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ins : HasInternalInsert (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (q : DeltaFormula 6) (param n : ℕ) (value : ℕ→ℕ)
    (ready : ∀ i,i<n→∃ c,q.realize (rawMem E) ![omega,param,nums i,value i,value (i+1),c]) :
    ∃ p,RawNumeralIteration (rawMem E) q omega param (nums 0) (value 0) (nums n) (value n) p := by
  let R := rawMem E
  have empty (x : ℕ) : ¬R x (nums 0) := fun h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  obtain ⟨graph,reads⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun j : Fin (n+1)=>nums j) (fun j=>value j)
  let c (j : Fin n) := Classical.choose (ready j j.isLt)
  have hC (j : Fin n) : q.realize R ![omega,param,nums j,value j,value ((j:ℕ)+1),c j] :=
    Classical.choose_spec (ready j j.isLt)
  obtain ⟨proofs,hProofs⟩ := actual_finite_member_set R (nums 0) empty ins c
  obtain ⟨fields,hFields⟩ := pair graph proofs
  obtain ⟨packet,hPacket⟩ := pair (nums (n+1)) fields
  refine ⟨packet,nums (n+1),fields,graph,proofs,hPacket,hFields,H.2.1 n,
    reads.runOn_numeral_arity H,?_ ,?_⟩
  · exact reads.1 (Fin.last n)
  · intro row hRow
    obtain ⟨j,hJ⟩ := reads.2 row hRow
    refine ⟨nums j,value j,hJ,?_⟩
    cases he : j.val with
    | zero =>
      exact Or.inl ⟨rfl,rfl⟩
    | succ i =>
      have hi : i<n := by omega
      let j' : Fin n := ⟨i,hi⟩
      let prev : Fin (n+1) := ⟨i,Nat.lt_trans hi (Nat.lt_succ_self n)⟩
      refine Or.inr ⟨nums i,H.member_nat_iff.mpr ⟨i,prev.isLt,rfl⟩,?_ ,value i,
        reads.1 prev,c j',(hProofs _).mpr ⟨j',rfl⟩,?_⟩
      · exact H.2.1 i
      · exact hC j'

theorem OmegaStandard.actual_numeral_iteration_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega param start n out packet : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    {q : DeltaFormula 6}
    (h : RawNumeralIteration (rawMem E) q omega param (nums 0) start (nums n) out packet)
    (good : ℕ→ℕ→Prop) (zeroGood : good 0 start)
    (stepGood : ∀ i prev next cert,good i prev→
      q.realize (rawMem E) ![omega,param,nums i,prev,next,cert]→good (i+1) next) :
    good n out := by
  let R := rawMem E
  obtain ⟨domain,fields,graph,proofs,_,_,hDom,_,atEnd,allRows⟩ := h
  have domEq : domain=nums (n+1) := ext _ _ (fun w=>(hDom w).trans (H.2.1 n w).symm)
  subst domain
  have success (i : ℕ) : ∀ y,RawRunValue R graph (nums i) y→good i y := by
    induction i with
    | zero =>
      intro y hy
      obtain ⟨r,hr,hPair⟩ := hy
      obtain ⟨j,v,hJV,read⟩ := allRows r hr
      obtain ⟨rfl,rfl⟩ := hPair.components_unique hJV
      rcases read with ⟨_,rfl⟩|⟨pred,_,hs,_⟩
      · exact zeroGood
      · exact (Bool.false_ne_true ((H.1 pred).symm.trans ((hs pred).mpr (Or.inr rfl)))).elim
    | succ i ih =>
      intro y hy
      obtain ⟨r,hr,hPair⟩ := hy
      obtain ⟨j,v,hJV,read⟩ := allRows r hr
      obtain ⟨rfl,rfl⟩ := hPair.components_unique hJV
      rcases read with ⟨zero,_⟩|⟨pred,hp,hs,previous,hPrev,cert,_,hQ⟩
      · exact (Nat.succ_ne_zero _ (H.nat_injective zero)).elim
      · obtain ⟨k,_,rfl⟩ := H.member_nat_iff.mp hp
        have e : nums (i+1)=nums (k+1) := ext _ _ (fun w=>(hs w).trans (H.2.1 k w).symm)
        have ik : i=k := Nat.succ.inj (H.nat_injective e)
        subst k
        exact stepGood i previous y cert (ih previous hPrev) hQ
  exact success n out atEnd

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_numeral_iteration_exists
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_numeral_iteration_sound
