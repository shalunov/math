import SharpActualEMPaddedRoots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Restrict the actual intrinsic decoder to the padded records.
Its rank is restricted, while its child and atomic edges are read
on the new domains. No grammar, rank or stock is supplied. -/
theorem sharp_actual_em_padded_decoder (V : ZFCModel.{0}) :
    ∃ P C K, V.Product V.omega V.omega P ∧ sharpEMPaddedCodes V P C ∧
      V.Map K C V.omega ∧
      (∀ tag, ∃ R, V.Rel C V.omega R (sharpRootRead V tag)) ∧
      (∀ tag, V.mem tag (sharpChildrenTags V) →
        ∃ R, V.Rel C C R (sharpChildRead V tag) ∧
          ∀ c d, V.mem c C → V.mem d C → V.atPair R c d →
            V.mem (V.app K d) (V.app K c)) := by
  obtain ⟨P,D,L,p,lm,codes,_,ops⟩ :=
    sharp_grammar_decoder V V.omega (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨C,cut⟩ := V.cut D (push V.omega (push (sharpTag V 8) (V.env V.empty)))
    (fun s => ∃ e k i g, g = V.ordered e k ∧ s 0 = V.ordered g i ∧
      ∃ b, V.mem b (s 1) ∧
        (∀ t u v, sharpTagAt V e t u v → V.mem t (s 2) ∧ V.mem u b ∧ V.mem v b) ∧
        ∀ j, V.mem j (s 1) → ¬ V.mem j b → V.atPair k j (s 3))
    (by unfold sharpTagAt; int16410)
  change ∀ c, V.mem c C ↔ V.mem c D ∧
    ∃ e k i g, g = V.ordered e k ∧ c = V.ordered g i ∧ sharpEMPadded V e k at cut
  have sub : V.sub C D := fun c cc => ((cut c).mp cc).1
  have stock : sharpEMPaddedCodes V P C := by
    intro c
    rw [cut,codes]
    constructor
    · rintro ⟨⟨e,k,i,em,km,io,rfl,r,g⟩,e',k',i',_,rfl,eq,h⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) eq).1
      exact ⟨e,k,i,em,km,io,rfl,r,g,h⟩
    · rintro ⟨e,k,i,em,km,io,rfl,r,g,h⟩
      exact ⟨⟨e,k,i,em,km,io,rfl,r,g⟩,e,k,i,_,rfl,rfl,h⟩
  obtain ⟨K,kr⟩ := V.relate C V.omega (V.env L)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel C V.omega K (fun c n => V.atPair L c n) at kr
  obtain ⟨km,read⟩ := kr.map (fun c cc => by
    obtain ⟨io,edge⟩ := lm.2 c (sub _ cc)
    exact ⟨_,io,edge,fun _ _ h => (map_at lm h).symm⟩)
  refine ⟨P,C,K,p,stock,km,?_,?_⟩
  · intro tag
    obtain ⟨R,r⟩ := V.relate C V.omega (V.env tag)
      (fun s => sharpRootRead V (s 2) (s 0) (s 1))
      (by unfold sharpRootRead sharpTagAt; int16410)
    exact ⟨R,r⟩
  · intro tag branch
    obtain ⟨S,s,lower⟩ := ops _ branch
    obtain ⟨R,r⟩ := V.relate C C (V.env tag)
      (fun w => sharpChildRead V (w 2) (w 0) (w 1))
      (by unfold sharpChildRead sharpTagAt; int16410)
    refine ⟨R,r,fun c d cc dc edge => ?_⟩
    rw [← map_at lm (read _ dc),← map_at lm (read _ cc)]
    exact lower _ _ (sub _ cc) (sub _ dc)
      ((s.2 _ _ (sub _ cc) (sub _ dc)).mpr ((r.2 _ _ cc dc).mp edge))

/-- All twelve parameters in their literal positions. A is the
original predicate, and the rooted code stock is precisely padded. -/
theorem sharp_actual_em_padded_grammar (V : ZFCModel.{0}) (A : V.obj) :
    ∃ (v : Nat → V.obj), ∃ P K, V.Product V.omega V.omega P ∧
      sharpEMPaddedCodes V P (v 0) ∧ SharpEMGrammarAt V A v K := by
  obtain ⟨P,C,K,p,stock,rank,atom,child⟩ := sharp_actual_em_padded_decoder V
  obtain ⟨EL,el⟩ := atom (sharpTag V 0)
  obtain ⟨ER,er⟩ := atom (sharpTag V 1)
  obtain ⟨ML,ml⟩ := atom (sharpTag V 2)
  obtain ⟨MR,mr⟩ := atom (sharpTag V 3)
  obtain ⟨Mk,mk⟩ := atom (sharpTag V 4)
  obtain ⟨l,r,b⟩ := sharp_child_tags V
  obtain ⟨Fl,fl,dl⟩ := child _ l
  obtain ⟨Fr,fr,dr⟩ := child _ r
  obtain ⟨Body,body,db⟩ := child _ b
  let v := push C (push V.omega (push V.empty (push EL (push ER (push ML (push MR
    (push Mk (push A (push Fl (push Fr (push Body (V.env V.empty))))))))))))
  refine ⟨v,P,K,p,stock,⟨rfl,rfl,rfl,fun _ => rfl,sharp_actual_em_padded_roots p stock,
    el,er,ml,mr,mk,fl,fr,body,rank,?_⟩⟩
  intro c d cc dc edge
  exact edge.elim (dl c d cc dc) (fun h => h.elim (dr c d cc dc) (db c d cc dc))

end IU13B2.Dyadic.InternalTree.Loom
