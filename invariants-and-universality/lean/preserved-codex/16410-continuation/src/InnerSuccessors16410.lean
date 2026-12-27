import InnerCardinals16410
/-! Selection of the two literal successor cardinals for L.
Every ambient cardinal remains a cardinal of the inner structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel
variable {M : ZFCModel.{0}} {i c : M.obj}

theorem next_inner (h : M.Card c) (u : M.mem i c) :
    ∃ j : Obj M, (j.val=c ∨ M.mem j.val c) ∧
      ∀ (a b k x : Obj M), x.val=i → (inner M a b k).Next x j := by
  obtain ⟨j,⟨o,⟨w,s⟩,v⟩,_⟩ := least_ord (P := fun d => cardL M d ∧ M.mem i d)
    ((cardL_df (DF.input M)).both (DP.mem (DF.const _ i) (DF.input M)))
    ⟨c,h.1,cardL_of_card h,u⟩
  have low (d) (r : cardL M d) (m : M.mem i d) : j=d ∨ M.mem j d := by
    rcases compare_ord o r.1 with e|e|e
    · exact .inl e
    · exact .inr e
    exact (v d e ⟨r,m⟩).elim
  refine ⟨⟨j,inL_ordinal o⟩,low c (cardL_of_card h) u,?_⟩
  intro a b k x e
  subst i
  exact ⟨(inner_card a b k _).mpr w,s,fun d p t =>
    Or.imp Subtype.ext id (low _ ((inner_card a b k d).mp p) t)⟩

theorem successors (M : ZFCModel.{0}) :
    ∃ a b : Obj M, (a.val=M.omegaOne ∨ M.mem a.val M.omegaOne) ∧
      (b.val=M.omegaTwo ∨ M.mem b.val M.omegaTwo) ∧
      ∀ k, (inner M a b k).Next (omegaL M) a ∧ (inner M a b k).Next a b := by
  obtain ⟨x,s,m⟩ := next_inner M.laws.omegaOne_spec.1 M.laws.omegaOne_spec.2.1
  have t := M.laws.omegaTwo_spec
  have u : M.mem x.val M.omegaTwo := s.elim (fun z => z.symm ▸ t.2.1) (t.1.1.1 _ t.2.1 _)
  obtain ⟨y,g,n⟩ := next_inner t.1 u
  exact ⟨x,y,s,g,fun k => ⟨m _ _ _ _ rfl,n _ _ _ _ rfl⟩⟩

theorem inner_remaining (M : ZFCModel.{0}) :
    ∃ a b : Obj M, ∀ k, let V := inner M a b k
      V.Next V.omega a ∧ V.Next a b ∧
      (V.ZFC ↔ (∀ X, ∃ i, V.Ordinal i ∧ V.Equinum X i) ∧ V.IsAleph a k) := by
  obtain ⟨a,b,_,_,s⟩ := successors M
  refine ⟨a,b,fun k => ⟨(s k).1,(s k).2,?_⟩⟩
  apply Iff.trans (inner_ZFC_iff a b k)
  exact ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h => ⟨h.1,(s k).1,(s k).2,h.2⟩⟩
end IU16410.Construct
