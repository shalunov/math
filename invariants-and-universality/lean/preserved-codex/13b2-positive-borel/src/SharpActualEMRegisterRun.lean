import SharpActualEMRegisterRealization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {N U Fix Codes Words C W Dom Eval Default Result : V.obj}

structure SharpEMRegisterRun (V : ZFCModel.{0})
    (N U Fix Codes Words Dom Eval Default Result : V.obj) : Prop where
  map : V.Map Result N U
  step : ∀ i, V.mem i N → ∃ a, V.Map a V.omega U ∧
    (∀ n j, V.mem n V.omega → V.mem j i → V.atPair (V.app Words i) n (V.ordered V.empty j) →
      V.app a n = V.app Result j) ∧
    (∀ n x, V.mem n V.omega → V.mem x Fix →
      V.atPair (V.app Words i) n (V.ordered (V.succ V.empty) x) → V.app a n = x) ∧
    let k := V.ordered (V.app Codes i) a
    ((V.mem k Dom ∧ V.atPair Eval k (V.app Result i)) ∨
      (¬ V.mem k Dom ∧ V.app Result i = Default))

theorem sharp_actual_em_register_run
    (on : V.Ordinal N) (codes : V.Map Codes N C) (words : V.Map Words N W)
    (fix : V.sub Fix U)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U) (du : V.mem Default U) :
    ∃ F Result, relativeHistory V (sharpActualTotalRegisterStep V
      (sharpActualRegisterParameters V N U Fix Codes Words Dom Eval Default)) N F ∧
      V.atPair F N Result ∧ SharpEMRegisterRun V N U Fix Codes Words Dom Eval Default Result := by
  obtain ⟨F,R,h,r,m,read⟩ := sharp_actual_register_evaluation on codes words fix legal eval du
  have good := sharp_actual_register_history_good on codes words fix legal eval du h
  have last := good N ((V.mem_succ _ _).mpr (.inr rfl)) R r
  refine ⟨F,R,h,r,m,?_⟩
  intro i hi
  obtain ⟨G,H,a,x,g,_,asgn,value,edge⟩ := read i hi
  have gm := (good i ((V.mem_succ _ _).mpr (.inl hi)) G g).1
  refine ⟨a,asgn.1,?_,?_,?_⟩
  · intro n j nn ji w
    have jg := (gm.2 _ ji).2
    have jr : V.atPair R j (V.app G j) := last.2 _ _ hi g _ jg
    exact (map_at asgn.1 ((asgn.2 _ nn).1 j _ _ ji rfl w jg)).trans (map_at m jr).symm
  · intro n x nn xf w
    exact map_at asgn.1 ((asgn.2 _ nn).2 x _ xf rfl w)
  · dsimp only
    rw [map_at m edge]
    exact value

/-- Induction on a separated set of bad register addresses. -/
theorem sharp_actual_em_register_closed {H : V.obj}
    (run : SharpEMRegisterRun V N U Fix Codes Words Dom Eval Default Result)
    (on : V.Ordinal N) (fix : V.sub Fix H) (dh : V.mem Default H)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (eval : V.Map Eval Dom U) (closed : sharpEMSelectorClosed V Dom Eval H) :
    V.Map Result N H := by
  obtain ⟨B,b⟩ := V.cut N (push Result (V.env H))
    (fun s => ∃ x, V.atPair (s 1) (s 0) x ∧ ¬ V.mem x (s 2)) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i N ∧ ∃ x, V.atPair Result i x ∧ ¬ V.mem x H at b
  refine ⟨run.map.1,fun i hi => ⟨?_,(run.map.2 i hi).2⟩⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨k,kb,min⟩ := V.laws.foundation B
    (nonempty_set ((b i).mpr ⟨hi,_,(run.map.2 _ hi).2,no⟩))
  obtain ⟨kn,x,kx,xh⟩ := (b _).mp kb
  have past (j : V.obj) (jk : V.mem j k) : V.mem (V.app Result j) H :=
    Classical.byContradiction fun bad => min j jk ((b j).mpr
      ⟨on.1 _ kn _ jk,_,(run.map.2 _ (on.1 _ kn _ jk)).2,bad⟩)
  obtain ⟨a,am,mov,fixed,value⟩ := run.step k kn
  have ah : V.Map a V.omega H := by
    refine ⟨am.1,fun n nn => ⟨?_,(am.2 _ nn).2⟩⟩
    obtain ⟨K,key,wm⟩ := legal k kn
    obtain ⟨tk,wt⟩ := wm.2 n nn
    rcases (key _).mp tk with ⟨j,jk,e⟩|⟨u,uf,e⟩
    · rw [mov _ _ nn jk (e ▸ wt)]
      exact past j jk
    · rw [fixed _ _ nn uf (e ▸ wt)]
      exact fix _ uf
  apply xh
  rw [← map_at run.map kx]
  rcases value with ⟨dp,edge⟩|⟨_,e⟩
  · rw [← map_at eval edge]
    exact closed _ _ ah dp
  · exact e.symm ▸ dh

end IU13B2.Dyadic.InternalTree.Loom
