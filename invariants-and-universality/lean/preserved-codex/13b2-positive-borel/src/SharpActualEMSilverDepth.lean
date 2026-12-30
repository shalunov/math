import SharpActualEMTestPoint
import SharpActualEMAccumHigh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v W Q D F T R I Z Y w : V.obj}
  {G : SharpEMDecoder V} {H : V.obj → Prop}
variable {β B x α X f u : V.obj} {J : V.obj → Prop}

/-- A direct witness for a bounded mark and a tagged witness otherwise.
No claim of acceptance is used in selecting the mark or its tail. -/
theorem sharp_actual_em_depth_input (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ H : V.obj → Prop, V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧ (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      ∀ w, ∃ y, ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
        (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
        (silverAt V sharpEMTheta x y ↔ sharpEMCheck V A w) := by
  by_cases bx : sharpEMBoundedMark V x
  · obtain ⟨γ,og,bg,xg,h⟩ := sharp_actual_em_bounded_tail m hx tail bx
    exact ⟨x,γ,_,og,bg,xg,fun _ h => h.1,h,fun w =>
      ⟨w,.inl ⟨bx,rfl,rfl⟩,(sharp_actual_em_silver_at V sharpEMValidator x w).trans
        (sharp_actual_em_validator_bounded bx)⟩⟩
  exact ⟨B,β,J,m.addresses.ord,fun _ h => h,m.bounded,fun _ h => h,tail,fun w =>
    ⟨_,.inr ⟨bx,rfl,rfl,sharp_actual_em_marked_codes m⟩,
      (sharp_actual_em_silver_at V sharpEMValidator x (V.ordered B w)).trans
        (sharp_actual_em_coded_iff bx m)⟩⟩

/-- Fix k and v and construct the two sets before choosing the word.
For each requested length, the word, the internal block and the bounded
set Y are independent of the decoder. Both equivalences refer to all
prescribed comparisons for the word, including points outside the block. -/
theorem sharp_actual_em_silver_depth (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ H : V.obj → Prop, ∃ k v,
      V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧ (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      groundGood V A H ∧ SharpEMSearchBound V A γ k ∧ H v ∧ V.mem k v ∧
      (∀ G : SharpEMDecoder V, ∃ I Z, SharpEMBoundedTest G A γ k v I Z) ∧
      ∀ d, V.Ordinal d → ∃ σ L F a Y y,
        let w := sharpEMWordWitness V γ σ σ L L
        let P := sharpEMWordPoint V A w
        ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
          (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
        SharpEMCandidateFacts V A γ w ∧ V.Map F (V.succ d) a ∧
        (∀ h, V.mem h (V.succ d) → V.mem v (V.app F h) ∧
          sharpEMAccum V H (V.app F h) ∧ P (V.app F h)) ∧
        (∀ h l, V.mem h (V.succ d) → V.mem l (V.succ d) → V.mem h l →
          V.mem (V.app F h) (V.app F l)) ∧
        (∀ i, V.mem i Y ↔ P i ∧ V.mem i k) ∧
        ∀ G : SharpEMDecoder V, ∀ I Z, SharpEMBoundedTest G A γ k v I Z →
          (sharpEMReturns G A P ↔ V.sub Y I) ∧
          (silverAt V sharpEMTheta x y ↔ V.mem Y Z) := by
  obtain ⟨A,γ,H,og,bg,ag,sub,t,tag⟩ := sharp_actual_em_depth_input m hx tail
  obtain ⟨k,bound⟩ := sharp_actual_em_search_bound V A γ
  obtain ⟨v,hv,kv⟩ := sharp_actual_em_receiver_cofinal og t.blocks k bound.ord
  have ov := (t.ord _ hv).1
  refine ⟨A,γ,H,k,v,og,bg,ag,sub,t,sharp_actual_em_tail_ground og ag t,bound,hv,kv,
    fun G => sharp_actual_em_bounded_test G og ag bound ov kv,?_⟩
  intro d od
  obtain ⟨σ,L,F,a,facts,fm,pts,inc⟩ :=
    sharp_actual_em_accum_high og ag t ov (sharp_em_succ_ordinal od)
  let w := sharpEMWordWitness V γ σ σ L L
  obtain ⟨y,form,read⟩ := tag w
  obtain ⟨Y,low⟩ := sharp_actual_em_low_names V A w k
  refine ⟨σ,L,F,a,Y,y,form,facts,fm,pts,inc,low,?_⟩
  intro G I Z test
  obtain ⟨vu,hu,pu⟩ := pts d ((V.mem_succ _ _).mpr (.inr rfl))
  have atU := test.transport og ag t (.inl hv) (.inr hu) (hu.1.1 _ vu _ kv)
  obtain ⟨frames,accept⟩ := atU.point facts pu low
  exact ⟨frames,read.trans accept⟩

end IU13B2.Dyadic.InternalTree.Loom
