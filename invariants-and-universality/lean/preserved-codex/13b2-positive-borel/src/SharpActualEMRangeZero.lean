import SharpActualEMRangeBad
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}

variable {R O C E S Z B F T a d : V.obj}

theorem sharp_actual_em_range_zero (iu : V.mem i U) (au : V.mem A U) (K : V.obj) :
    ∃ b, V.Map b V.omega U ∧ sharpEMRangeRow V K i A V.empty b := by
  obtain ⟨b,r⟩ := V.relate V.omega U (push V.empty (push i (V.env A)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (s 0 ≠ s 2 ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega U b (fun h x => (h = V.empty ∧ x = i) ∨ (h ≠ V.empty ∧ x = A)) at r
  obtain ⟨bm,_⟩ := r.map (fun h _ => by
    by_cases e : h = V.empty
    · exact ⟨_,iu,.inl ⟨e,rfl⟩,fun _ _ t => t.elim And.right (fun q => (q.1 e).elim)⟩
    exact ⟨_,au,.inr ⟨e,rfl⟩,fun _ _ t => t.elim (fun q => (e q.1).elim) And.right⟩)
  have z := V.laws.infinity.1.1
  have zs : V.mem V.empty (V.succ V.empty) := (V.mem_succ _ _).mpr (.inr rfl)
  have non (h) (hw : V.mem h V.omega) (ne : h ≠ V.empty) :=
    map_at bm ((r.2 _ _ hw au).mpr (.inr ⟨ne,rfl⟩))
  exact ⟨b,bm,fun _ e => (V.laws.empty_spec _ e).elim,
    map_at bm ((r.2 _ _ z iu).mpr (.inl ⟨rfl,rfl⟩)),
    non _ (V.laws.infinity.1.2 _ z) (fun e => V.laws.empty_spec _ (e ▸ zs)),
    fun _ hw ns => non _ hw (fun e => ns (e.symm ▸ zs))⟩

theorem sharp_actual_em_range_base (low : sharpEMRealizingLevel V A γ σ τ L M i u U)
    (high : sharpEMRealizingLevel V A γ σ τ L M j t X)
    (f : sharpEMCutFrame V A u U O C E S) (g : sharpEMCutFrame V A t X Z B F T)
    (K R : V.obj) (dc : V.mem d C) :
    sharpEMRangeAll V K i A V.empty U S d ↔ sharpEMRangeAll V R j A V.empty X T d := by
  obtain ⟨_,_,iu,au,_⟩ := low.height
  obtain ⟨_,_,jx,ax,_⟩ := high.height
  obtain ⟨a,am,ar⟩ := sharp_actual_em_range_zero iu au K
  obtain ⟨b,bm,br⟩ := sharp_actual_em_range_zero jx ax R
  have test (a b) (am : V.Map a V.omega U) (bm : V.Map b V.omega X)
      (ar : sharpEMRangeRow V K i A V.empty a) (br : sharpEMRangeRow V R j A V.empty b) :
      V.atPair S d a ↔ V.atPair T d b := by
    obtain ⟨_,_,_,_,_,_,_,_,s⟩ := low
    obtain ⟨_,_,_,_,_,_,_,_,r⟩ := high
    apply sharp_actual_em_word_lift s r f g am bm _ dc
    intro h hw
    by_cases e : h = V.empty
    · subst h
      exact .inr ⟨ar.2.1,br.2.1⟩
    have ns (m : V.mem h (V.succ V.empty)) :=
      e (((V.mem_succ _ _).mp m).resolve_left (V.laws.empty_spec _))
    have ha := ar.2.2.2 _ hw ns
    exact .inl ⟨ha.trans (br.2.2.2 _ hw ns).symm,.inl ha⟩
  exact ⟨fun l _ m r => (test _ _ am m ar r).mp (l _ am ar),
    fun l _ m r => (test _ _ m bm r br).mpr (l _ bm br)⟩

end IU13B2.Dyadic.InternalTree.Loom
