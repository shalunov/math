import SharpActualEMChangedTrial
import SharpActualEMGapTrial
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y W Q D E S : V.obj} {H : V.obj → Prop}

theorem SharpEMRealizationTest.trials (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (g : sharpEMCutFrame V A v W Q D E S) :
    let w := sharpEMWordWitness V γ σ σ L L
    (sharpEMOffTailReturns G A (sharpEMWordPoint V A w) H ↔
      ¬ sharpEMGapTrial G A γ σ L Y v W Q S H) ∧
    (sharpEMCheck V A w ↔
      ¬ sharpEMGapTrial G A γ σ L Y v W Q S H ∧ ¬ sharpEMChangedTrial G A Y W Q E S) := by
  have og := q.facts.bound
  have ag := q.facts.mark
  have ov := (q.tail.ord _ q.hv).1
  obtain ⟨_,_,test⟩ := sharp_actual_em_bounded_test G og ag q.bound ov q.kv
  obtain ⟨j,t,X,vj,hj,_,row⟩ := q.high
  have point := sharp_actual_em_realizing_level.mpr ⟨_,_,row⟩
  obtain ⟨returns,all⟩ := test.off_tail og ag q.tail (.inl q.hv) q.facts
    (.inr hj) (hj.1.1 _ vj _ q.kv) point q.low
  intro w
  refine ⟨returns.trans (q.gap G g),all.trans (and_congr (q.gap G g) ?_)⟩
  rw [← q.changed G g]
  refine ⟨fun h => h _ _ _ _ _ g,?_⟩
  intro step W' Q' D' E' S' cap
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique cap g
  exact step

variable {α X R β f B T u x : V.obj} {J : V.obj → Prop}

/-- Original marked input, with both restrictions proved on the very
same bounded set and a single tested frame. No presupposition of
acceptance enters construction of the level, word, or witness. -/
theorem sharp_actual_em_silver_trials (m : Marked V α X R β f B T u x)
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
          (sharpEMOffTailReturns G A (sharpEMWordPoint V A w) H ↔
            ¬ sharpEMGapTrial G A γ σ L Y v W Q S H) ∧
          (silverAt V sharpEMTheta x y ↔
            ¬ sharpEMGapTrial G A γ σ L Y v W Q S H ∧ ¬ sharpEMChangedTrial G A Y W Q E S) := by
  obtain ⟨A,γ,H,og,bg,ag,sub,th,tag⟩ := sharp_actual_em_depth_input m hx tail
  obtain ⟨k,v,bound,hv,kv,pick⟩ := sharp_actual_em_realization_test og ag th
  obtain ⟨W,Q,D,E,S,g⟩ := sharp_actual_em_cut_at A (th.ord _ hv).1
  refine ⟨A,γ,H,k,v,W,Q,D,E,S,og,bg,ag,sub,th,sharp_actual_em_tail_ground og ag th,
    bound,hv,kv,g,?_⟩
  intro d od
  obtain ⟨σ,L,Y,F,t,U,q,fm,ht,pts,inc⟩ := pick d od
  obtain ⟨y,form,read⟩ := tag (sharpEMWordWitness V γ σ σ L L)
  refine ⟨σ,L,Y,F,t,U,y,form,q,fm,ht,pts,inc,?_⟩
  intro G
  obtain ⟨ret,pass⟩ := q.trials G g
  exact ⟨ret,read.trans pass⟩

end IU13B2.Dyadic.InternalTree.Loom
