import SharpActualEMWordTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B β γ x α X R f T u w : V.obj} {J I : V.obj → Prop}

theorem sharp_actual_em_raise_tail
    (h : forcingTail V I J (fun z => z = B) β) (og : V.Ordinal γ) :
    forcingTail V I (fun i => J i ∧ V.mem γ i) (fun z => z = B) γ := by
  constructor
  · exact fun _ ji => ⟨(h.ord _ ji.1).1,ji.2⟩
  · intro d k od ok
    have bound : ∃ z, V.Ordinal z ∧ ∀ i, V.Ordinal i → V.mem z i → V.mem γ i ∧ V.mem k i := by
      rcases sharp_actual_em_receiver_compare og ok with eq|lt|gt
      · subst k
        exact ⟨γ,og,fun _ _ v => ⟨v,v⟩⟩
      · exact ⟨k,ok,fun _ o v => ⟨o.1 _ v _ lt,v⟩⟩
      · exact ⟨γ,og,fun _ o v => ⟨v,o.1 _ v _ gt⟩⟩
    obtain ⟨z,oz,above⟩ := bound
    obtain ⟨F,Y,m,grow,inc⟩ := h.blocks d z od oz
    refine ⟨F,Y,m,fun i id => ?_,inc⟩
    obtain ⟨j,l⟩ := grow i id
    obtain ⟨a,b⟩ := above _ (h.ord _ j).1 l
    exact ⟨⟨j,a⟩,b⟩
  · intro i ji n s t l r
    exact h.good _ ji.1 n s t ⟨fun a => ⟨(l.1 a).1.1,(l.1 a).2⟩,l.2⟩
      ⟨fun a => ⟨(r.1 a).1.1,(r.1 a).2⟩,r.2⟩
  · exact fun i j => h.cuts i j.1

theorem sharp_actual_em_marked_bound (ob : V.Ordinal β) (bb : V.sub B β)
    (hx : sharpLiteralConstructible V B x) :
    ∃ γ, V.Ordinal γ ∧ V.sub B γ ∧ V.sub β γ ∧ (sharpEMBoundedMark V x → V.sub x γ) ∧
      ∀ a W, V.Ordinal a → V.mem γ a → relativeLast V (sharpMarkedDefBase V B) a W → V.mem x W := by
  obtain ⟨b,K,ok,hk,xk⟩ := hx
  have bound : ∃ z, V.Ordinal z ∧ V.sub β z ∧ V.sub b z := by
    rcases sharp_actual_em_receiver_compare ob ok with eq|lt|gt
    · subst b
      exact ⟨β,ob,fun _ h => h,fun _ h => h⟩
    · exact ⟨b,ok,ok.1 _ lt,fun _ h => h⟩
    · exact ⟨β,ob,fun _ h => h,ob.1 _ gt⟩
  obtain ⟨γ,og,bg,kg⟩ := bound
  refine ⟨γ,og,fun _ h => bg _ (bb _ h),bg,?_,?_⟩
  · rintro ⟨c,oc,xc⟩ y yx
    obtain ⟨F,hist,last⟩ := hk
    obtain ⟨tr,_,seg⟩ := sharp_actual_em_history_stages ok hist _ ((V.mem_succ _ _).mpr (.inr rfl)) _ last
    exact kg _ ((seg _ (ord_mem oc (xc _ yx))).mp (tr _ xk _ yx))
  · intro a W oa ga level
    obtain ⟨O,canon,_⟩ := sharp_actual_em_canonical_at oa level
    have ba : b = a ∨ V.mem b a :=
      sharp_em_transitive_subordinal ok.1 oa (fun _ h => oa.1 _ ga _ (kg _ h))
    exact (sharp_actual_em_canonical_initial oa canon ok ba hk).1 _ xk

/-- These are precisely the two comparisons that remain after the
candidate construction. The first concerns the cuts at the points
themselves. The second is over all internally finite tuples. -/
def sharpEMCompatibility (V : ZFCModel.{0}) (B : V.obj) (P : V.obj → Prop) : Prop :=
  (∀ i j, P i → P j → V.mem i j → ∀ U O C E S W R D F T,
    sharpEMCutFrame V B i U O C E S → sharpEMCutFrame V B j W R D F T →
      ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a)) ∧
  (∀ j, P j → ∀ U O C E S, sharpEMCutFrame V B j U O C E S →
    sharpEMFrameGood V B U C S (fun i => P i ∧ V.mem i j))

/-- Same arguments as the marked receiver. The conclusion records
the candidate and an exact equivalence, without claiming the last two
compatibility tests. For bounded x the direct test must be at x. -/
theorem sharp_actual_em_marked_candidate
    (mark : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ γ σ τ L D,
      let w := sharpEMWordWitness V γ σ τ L D
      let P := sharpEMWordPoint V B w
      V.Ordinal γ ∧ V.sub B γ ∧ V.sub β γ ∧ (sharpEMBoundedMark V x → V.sub x γ) ∧
      (∃ j i a W U g Fixed Key Words Z A Y, J j ∧ J i ∧ J a ∧ P i ∧
        imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U ∧ V.mem x W ∧
        sharpEMWordRows V B γ σ τ L D i a W U g Fixed Key Words Z A Y ∧
        sharpEMWordTruth V B γ (fun r => J r ∧ V.mem γ r) j g Fixed Key Words D) ∧
      (∀ i, P i → V.Ordinal i ∧ V.mem γ i ∧ (¬ ∃ z, V.mem z i ∧ i = V.succ z) ∧
        ∀ W, relativeLast V (sharpMarkedDefBase V B) i W → V.mem x W) ∧
      longBlocks V P ∧
      (sharpEMValidator.holds V.mem (push B (V.env w)) ↔ sharpEMCompatibility V B P) ∧
      (¬ sharpEMBoundedMark V x → sharpEMCompatibility V B P →
        sharpEMValidator.holds V.mem (push x (V.env (V.ordered B w)))) := by
  obtain ⟨γ,og,bg,bb,bx,above⟩ :=
    sharp_actual_em_marked_bound mark.addresses.ord mark.bounded hx
  obtain ⟨σ,τ,L,D,j,i,a,W,U,g,Fixed,Key,Words,Z,A,Y,jj,ji,ja,_,cut,h,truth,lim,blocks,_⟩ :=
    sharp_actual_em_canonical_candidate og bg (sharp_actual_em_raise_tail tail og)
  let w := sharpEMWordWitness V γ σ τ L D
  let P := sharpEMWordPoint V B w
  have pi : P i := sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,h⟩
  have xw : V.mem x W := by
    obtain ⟨_,_,_,_,f,_⟩ := h.1.2.2.1
    exact above _ _ f.1.1 ja.2 (sharp_actual_em_order_last f.1.2)
  have check : sharpEMCompatibility V B P → sharpEMCheck V B w :=
    fun compat => ⟨⟨γ,og,bg,lim⟩,blocks,compat⟩
  refine ⟨γ,σ,τ,L,D,og,bg,bb,bx,⟨j,i,a,W,U,g,Fixed,Key,Words,Z,A,Y,jj.1,ji.1,ja.1,pi,cut,xw,h,truth⟩,
    fun r hr => ?_,blocks,?_,fun unb compat => sharp_actual_em_validator_coded unb mark (check compat)⟩
  · obtain ⟨o,gr,l⟩ := lim r hr
    exact ⟨o,gr,l,fun N => above _ N o gr⟩
  · exact (sharp_actual_em_validator_bounded ⟨γ,og,bg⟩).trans ⟨fun ok => ok.2.2,check⟩

end IU13B2.Dyadic.InternalTree.Loom
