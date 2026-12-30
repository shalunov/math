import SharpActualEMOvertake
import SharpActualEMFrontRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}


/-- The distinct residual conditions are tested in one frame. -/
theorem SharpEMRealizationTest.bridges (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D E T) :
    let w := sharpEMWordWitness V γ σ σ L L
    (sharpEMOffTailReturns G A (sharpEMWordPoint V A w) H ↔
      ¬ sharpEMVerticalGap G A γ σ L Y v W Q T H) ∧
    (sharpEMCheck V A w ↔
      ¬ sharpEMVerticalGap G A γ σ L Y v W Q T H ∧ ¬ sharpEMFrontTrial G A Y W Q E T) := by
  obtain ⟨ret,ok⟩ := q.trials G cut
  have vg := not_congr (q.vertical_gap G cut)
  exact ⟨ret.trans vg,ok.trans (and_congr vg (not_congr (q.changed_front G cut)))⟩

variable {α X R β f B T u x : V.obj} {J : V.obj → Prop}

/-- Specialize the local agreement and both reductions at the
original marked input. The same selected word is used throughout.
The final equivalence does not assert either exclusion. -/
theorem sharp_actual_em_silver_bridges (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ H : V.obj → Prop, ∃ k v W Q D E S,
      V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧ (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      groundGood V A H ∧ SharpEMSearchBound V A γ k ∧ H v ∧ V.mem k v ∧
      sharpEMCutFrame V A v W Q D E S ∧
      ∀ d, V.Ordinal d → ∃ σ L Y F t U y,
        let w := sharpEMWordWitness V γ σ σ L L
        ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
          (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
        SharpEMRealizationTest V A γ k v σ L Y H ∧
        V.Map F (V.succ d) t ∧ sharpEMAccum V H t ∧
        (∀ h, V.mem h (V.succ d) → V.mem v (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
          sharpEMRealizingLevel V A γ σ σ L L (V.app F h) t U) ∧
        (∀ h l, V.mem h (V.succ d) → V.mem l (V.succ d) → V.mem h l →
          V.mem (V.app F h) (V.app F l)) ∧
        ∀ G : SharpEMDecoder V,
          (∀ i r K Z O C N P R C' N' P',
            sharpEMRealizingLevel V A γ σ σ L L i r Z →
            sharpEMCutFrame V A i K O C N P → sharpEMCutFrame V A r Z R C' N' P' →
            sharpEMNegativeClosed G K Z R P' ∧
              ∀ c a, V.mem c C → V.mem a N → (V.atPair P c a ↔ V.atPair P' c a)) ∧
          (sharpEMOffTailReturns G A (sharpEMWordPoint V A w) H ↔
            ¬ sharpEMVerticalGap G A γ σ L Y v W Q S H) ∧
          (silverAt V sharpEMTheta x y ↔
            ¬ sharpEMVerticalGap G A γ σ L Y v W Q S H ∧ ¬ sharpEMFrontTrial G A Y W Q E S) := by
  obtain ⟨A,γ,H,k,v,W,Q,D,E,S,og,bg,ag,sub,th,ground,bound,hv,kv,cut,choose⟩ :=
    sharp_actual_em_silver_trials m hx tail
  refine ⟨A,γ,H,k,v,W,Q,D,E,S,og,bg,ag,sub,th,ground,bound,hv,kv,cut,?_⟩
  intro d od
  obtain ⟨σ,L,Y,F,t,U,y,form,q,fm,ht,pts,inc,read⟩ := choose d od
  refine ⟨σ,L,Y,F,t,U,y,form,q,fm,ht,pts,inc,?_⟩
  intro G
  have vg := not_congr (q.vertical_gap G cut)
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ low f g =>
    ⟨q.local_closed G low f g,q.local_truth G low f g⟩,
    (read G).1.trans vg,
    (read G).2.trans (and_congr vg (not_congr (q.changed_front G cut)))⟩

end IU13B2.Dyadic.InternalTree.Loom
