import SharpActualEMCrossGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

variable {α X R β f B T u x : V.obj} {J : V.obj → Prop}

/-- Specialize the local agreement and both reductions at the
original marked input. The same selected word is used throughout.
The local result is imported unchanged. The final equivalence
requires two exclusions, neither of which is assumed here. -/
theorem sharp_actual_em_silver_crossings (m : Marked V α X R β f B T u x)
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
            ¬ sharpEMCrossGap G A γ σ L Y v W Q S H) ∧
          (silverAt V sharpEMTheta x y ↔
            ¬ sharpEMCrossGap G A γ σ L Y v W Q S H ∧ ¬ sharpEMCrossTrial G A Y W Q S) := by
  obtain ⟨A,γ,H,k,v,W,Q,D,E,S,og,bg,ag,sub,th,ground,bound,hv,kv,cut,choose⟩ :=
    sharp_actual_em_silver_bridges m hx tail
  refine ⟨A,γ,H,k,v,W,Q,D,E,S,og,bg,ag,sub,th,ground,bound,hv,kv,cut,?_⟩
  intro d od
  obtain ⟨σ,L,Y,F,t,U,y,form,q,fm,ht,pts,inc,read⟩ := choose d od
  refine ⟨σ,L,Y,F,t,U,y,form,q,fm,ht,pts,inc,?_⟩
  intro G
  obtain ⟨localRead,off,accept⟩ := read G
  have gap := not_congr (q.cross_gap G cut)
  exact ⟨localRead,off.trans gap,accept.trans (and_congr gap (not_congr (q.cross_change G cut)))⟩

end IU13B2.Dyadic.InternalTree.Loom
