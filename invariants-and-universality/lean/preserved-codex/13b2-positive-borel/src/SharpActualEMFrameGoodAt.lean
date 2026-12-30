import SharpActualEMFrameGood
import SharpActualEMPairwiseElementary
import SharpActualEMOrdinalRow
import SharpActualEMTicketOrderPrelude

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U C E S i : V.obj} {J : V.obj → Prop}

/-- Simultaneous filling keeps a relation at every internal slot, including
nonstandard slots, by starting with a constant related pair and pushing
the finite prefix of the two external assignments. -/
theorem sharp_actual_em_fill_related (P : V.obj → V.obj → Prop) (k : Nat)
    (u v : Nat → V.obj)
    (h : ∀ j, V.mem (u j) U ∧ V.mem (v j) U ∧ P (u j) (v j)) :
    ∃ a b, V.Map a V.omega U ∧ V.Map b V.omega U ∧
      (∀ j, j < k → sharpExternalEnv V a j = u j) ∧
      (∀ j, j < k → sharpExternalEnv V b j = v j) ∧
      ∀ p, V.mem p V.omega → P (V.app a p) (V.app b p) := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨a,am,av⟩ := sharp_em_constant_assignment (h 0).1
    obtain ⟨b,bm,bv⟩ := sharp_em_constant_assignment (h 0).2.1
    refine ⟨a,b,am,bm,fun j hj => (Nat.not_lt_zero j hj).elim,
      fun j hj => (Nat.not_lt_zero j hj).elim,fun p hp => ?_⟩
    rw [av p hp,bv p hp]
    exact (h 0).2.2
  | succ k ih =>
    obtain ⟨a,b,am,bm,av,bv,r⟩ := ih (fun j => u (j+1)) (fun j => v (j+1)) (fun j => h _)
    obtain ⟨a',ma,pa⟩ := sharp_assignment_push_exists (h 0).1 am
    obtain ⟨b',mb,pb⟩ := sharp_assignment_push_exists (h 0).2.1 bm
    refine ⟨a',b',ma,mb,?_,?_,?_⟩
    · rw [sharp_external_env_push V am ma pa]
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact av j (Nat.lt_of_succ_lt_succ hj)
    · rw [sharp_external_env_push V bm mb pb]
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact bv j (Nat.lt_of_succ_lt_succ hj)
    · intro p hp
      rcases V.pred p hp with rfl | ⟨q,hq,rfl⟩
      · rw [map_at ma pa.1,map_at mb pb.1]
        exact (h 0).2.2
      · rw [map_at ma (pa.2 _ _ _ hq rfl (am.2 q hq).2),
          map_at mb (pb.2 _ _ _ hq rfl (bm.2 q hq).2)]
        exact r q hq

/-- A standard finite ordinal has exactly its standard predecessors. -/
theorem sharp_actual_em_tag_members (V : ZFCModel.{0}) (n : Nat) (x : V.obj) :
    V.mem x (sharpTag V n) ↔ ∃ j : Fin n, x = sharpTag V j.val := by
  constructor
  · induction n with
    | zero => exact fun h => (V.laws.empty_spec _ h).elim
    | succ n ih =>
      intro h
      rcases (V.mem_succ (sharpTag V n) x).mp h with h|e
      · obtain ⟨j,rfl⟩ := ih h
        exact ⟨j.castSucc,rfl⟩
      · exact ⟨Fin.last n,e⟩
  · rintro ⟨j,rfl⟩
    exact emCompiler_sharp_tag_lt V j.val n j.isLt

/-- Encode an actual external tuple as a map on its precise internal
finite ordinal. No assertion about standardness of arbitrary lengths
in the ambient omega is needed. -/
theorem sharp_actual_em_frame_tuple {n : Nat} {s : Fin n → V.obj}
    (au : V.mem A U) (ju : ∀ x, J x → V.mem x U) (l : later V J i s) :
    ∃ z, sharpEMFrameLater V U J i (sharpTag V n) z ∧
      ∀ j : Fin n, V.app z (sharpTag V j.val) = s j := by
  let u : Nat → V.obj := fun j => if h : j < n then s ⟨j,h⟩ else A
  have hu (j : Nat) : V.mem (u j) U := by
    unfold u
    split
    · exact ju _ (l.1 _).1
    · exact au
  obtain ⟨g,gm,gv⟩ := sharp_actual_em_fill_slots n u hu
  have sub : V.sub (sharpTag V n) V.omega :=
    V.omega_ord.1 _ (emCompiler_sharp_tag_natural V n)
  obtain ⟨z,zm,read⟩ := sharp_restrict_assignment gm sub
  have value (j : Fin n) : V.app z (sharpTag V j.val) = s j := by
    have jn := emCompiler_sharp_tag_lt V j.val n j.isLt
    have eq := map_at zm ((read _ _ jn).mp (gm.2 _ (sub _ jn)).2)
    exact eq.trans ((gv _ j.isLt).trans (dite_eq_left j.isLt))
  refine ⟨z,⟨zm,?_,?_⟩,value⟩
  · intro k hk
    obtain ⟨j,rfl⟩ := (sharp_actual_em_tag_members V n k).mp hk
    rw [value j]
    exact l.1 j
  · intro k m hk hm hkm
    obtain ⟨a,rfl⟩ := (sharp_actual_em_tag_members V n k).mp hk
    obtain ⟨b,rfl⟩ := (sharp_actual_em_tag_members V n m).mp hm
    obtain ⟨q,e⟩ := (sharp_actual_em_tag_members V b.val _).mp hkm
    have e' := emCompiler_sharp_tag_injective V e
    rw [value a,value b]
    exact l.2 a b (show a.val < b.val from e'.symm ▸ q.isLt)

/-- Literal equality on all admissible internal tuples implies the
receiver's ordinary indiscernibility statement on the entire level. -/
theorem sharp_actual_em_frame_good_at (f : sharpEMTicketFrame V A U C E S)
    (au : V.mem A U) (ju : ∀ x, J x → V.mem x U) (below : ∀ x, J x → V.sub x U)
    (h : sharpEMFrameGood V A U C S J) :
    goodAt V (fun x => V.mem x U) J (fun x => x = A) := by
  intro i ji n s t l r u v changeAt φ
  obtain ⟨z,zl,zv⟩ := sharp_actual_em_frame_tuple au ju l
  obtain ⟨w,wr,wv⟩ := sharp_actual_em_frame_tuple au ju r
  let P := sharpEMFrameVaries V A i (sharpTag V n) z w
  have hv (j : Nat) : V.mem (u j) U ∧ V.mem (v j) U ∧ P (u j) (v j) := by
    rcases changeAt j with ⟨e,d⟩|⟨a,m,p⟩
    · have q : V.mem (u j) U := d.elim (fun eq => eq.symm ▸ au) (below i ji _)
      exact ⟨q,e ▸ q,.inl ⟨e,d⟩⟩
    · exact ⟨m ▸ ju _ (l.1 a).1,p ▸ ju _ (r.1 a).1,
        .inr ⟨_,emCompiler_sharp_tag_lt V _ _ a.isLt,(zv a).trans m,(wv a).trans p⟩⟩
  obtain ⟨k,slots⟩ := sharp_actual_em_formula_slots V φ
  obtain ⟨a,b,am,bm,av,bv,rel⟩ := sharp_actual_em_fill_related P k u v hv
  obtain ⟨c,row⟩ := sharp_actual_em_uniform_ordinary_row V 0 φ
  obtain ⟨cc,read⟩ := row _ _ _ _ _ f
  have e := h i ji _ (emCompiler_sharp_tag_natural V n) z w zl wr a b am bm rel c cc
  exact (slots U _ u av).symm.trans ((read _ am).symm.trans
    (e.trans ((read _ bm).trans (slots U _ v bv))))

end IU13B2.Dyadic.InternalTree.Loom
