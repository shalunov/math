import SharpActualEMPairFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {J I : V.obj → Prop} {A b i j p q K W O Q C E S D F T β : V.obj}

/-- This compares the actual pair, never two different generating caps. -/
theorem sharp_actual_em_pair_closed_iff (G : SharpEMDecoder V)
    (small : sharpEMCutFrame V A i K O C E S)
    (big : sharpEMCutFrame V A j W Q D F T) (ij : V.mem i j)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    sharpEMNegativeClosed G K W Q T ↔
      ∀ b, V.mem b i → sharpEMPairTest V A b i j := by
  rw [sharp_actual_em_negative_closed_iff G small big ij,
      ← sharp_actual_em_slice_limit small big ij lim]
  constructor
  · intro ok b bi
    obtain ⟨_,_,_,_,_,low⟩ := sharp_actual_em_cut_at A (ord_mem small.1.1 bi)
    obtain ⟨_,l,r⟩ := ok _ _ bi (sharp_actual_em_order_last low.1.2)
    exact ⟨_,_,_,_,_,_,low,l,r⟩
  · intro ok b X bi level
    obtain ⟨_,_,_,_,f,_⟩ := sharp_actual_em_cut_frame (ord_mem small.1.1 bi) level
    obtain ⟨_,_,_,_,_,d,g,l,r⟩ := ok b bi
    obtain ⟨rfl,_,_,_,_⟩ := sharp_actual_em_cut_unique f g
    exact ⟨d,l,r⟩

/-- Existence of a positive instance arbitrarily far to the right, on the
original points. This does not require a definition of their class. -/
theorem sharp_actual_em_pair_positive (A : V.obj)
    (ord : ∀ x, J x → V.Ordinal x) (blocks : longBlocks V J)
    (oi : V.Ordinal i) (bi : V.mem b i) :
    ∃ p q, J p ∧ J q ∧ V.mem i p ∧ V.mem p q ∧ sharpEMPairTest V A b p q := by
  have ob := ord_mem oi bi
  obtain ⟨_,_,_,_,_,f⟩ := sharp_actual_em_cut_at A ob
  obtain ⟨p,q,d,jp,jq,_,ip,pq,l,r⟩ :=
    sharp_actual_em_pair_collision_above ord blocks ob (sharp_actual_em_order_last f.1.2) oi
  exact ⟨p,q,jp,jq,ip,pq,_,_,_,_,_,d,f,l,r⟩

/-- Only a positive witness to the right needs to be transferred. The
invariance is across pairs at a fixed b. The output covers every b at
once for the *same* i and j and hence every original assignment. -/
theorem sharp_actual_em_pair_bridge (G : SharpEMDecoder V)
    (ord : ∀ x, J x → V.Ordinal x) (blocks : longBlocks V J)
    (small : sharpEMCutFrame V A i K O C E S)
    (big : sharpEMCutFrame V A j W Q D F T) (ij : V.mem i j)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    sharpEMNegativeClosed G K W Q T ↔
      ∀ b p q, V.mem b i → J p → J q → V.mem j p → V.mem p q →
        sharpEMPairTest V A b p q → sharpEMPairTest V A b i j := by
  rw [sharp_actual_em_pair_closed_iff G small big ij lim]
  refine ⟨fun h b _ _ bi _ _ _ _ _ => h _ bi, ?_⟩
  intro h b bi
  obtain ⟨p,q,jp,jq,jp',pq,yes⟩ :=
    sharp_actual_em_pair_positive A ord blocks big.1.1 (big.1.1.1 _ ij _ bi)
  exact h b p q bi jp jq jp' pq yes

abbrev sharpEMPairEnv (V : ZFCModel.{0}) (A b i j : V.obj) :=
  push A (push b (push i (push j (V.env A))))

theorem sharp_actual_em_pair_inner
    (ord : ∀ x, J x → V.Ordinal x) (good : goodAt V I J (fun x => x = A))
    (bi : V.mem b i) (ji : J i) (jj : J j) (jp : J p) (jq : J q)
    (ij : V.mem i j) (later' : V.mem j p) (pq : V.mem p q)
    (φ : Formula) :
    sharpClassSat V.mem I (sharpEMPairEnv V A b i j) φ ↔
      sharpClassSat V.mem I (sharpEMPairEnv V A b p q) φ := by
  have ip := (ord _ jp).1 _ later' _ ij
  have iq := (ord _ jq).1 _ pq _ ip
  exact sharp_actual_em_good_pair_formula good ji bi ji jj jp jq
    (IU16410.not_self V _) (fun ji' => IU16410.not_self V _ ((ord _ jj).1 _ ij _ ji'))
    (fun pi => IU16410.not_self V _ ((ord _ jp).1 _ ip _ pi))
    (fun qi => IU16410.not_self V _ ((ord _ jq).1 _ iq _ qi)) ij pq φ

/-- A failed selector row on the original tail exhibits two actual
pairs with a common ordinary type over L[A] and opposite ambient readings
of the single fixed formula. No relativized formula is assumed absolute. -/
theorem sharp_actual_em_tail_separation (G : SharpEMDecoder V)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (ji : J i) (jj : J j) (ij : V.mem i j)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (small : sharpEMCutFrame V A i K O C E S)
    (big : sharpEMCutFrame V A j W Q D F T)
    (bad : ¬ sharpEMNegativeClosed G K W Q T) :
    ∃ b p q, V.mem b i ∧ J p ∧ J q ∧ V.mem j p ∧ V.mem p q ∧
      (∀ φ, sharpClassSat V.mem (sharpLiteralConstructible V A) (sharpEMPairEnv V A b i j) φ ↔
        sharpClassSat V.mem (sharpLiteralConstructible V A) (sharpEMPairEnv V A b p q) φ) ∧
      ¬ sharpEMPairFormula.holds V.mem (sharpEMPairEnv V A b i j) ∧
        sharpEMPairFormula.holds V.mem (sharpEMPairEnv V A b p q) := by
  have ord := fun x h => (tail.ord x h).1
  apply Classical.byContradiction
  intro none
  apply bad
  apply (sharp_actual_em_pair_bridge G ord tail.blocks small big ij lim).mpr
  intro b p q bi jp jq later' pq yes
  apply Classical.byContradiction
  intro no
  exact none ⟨b,p,q,bi,jp,jq,later',pq,
    sharp_actual_em_pair_inner ord tail.good bi ji jj jp jq ij later' pq,
    fun h => no ((sharp_actual_em_pair_formula_holds V (sharpEMPairEnv V A b i j)).mp h),
    (sharp_actual_em_pair_formula_holds V (sharpEMPairEnv V A b p q)).mpr yes⟩
end IU13B2.Dyadic.InternalTree.Loom
