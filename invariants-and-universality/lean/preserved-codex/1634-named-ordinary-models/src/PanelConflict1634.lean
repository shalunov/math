import SignalTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

include B v s in
theorem panel_tests (dm : D ∈ M) (h : PanelFamily C D) :
    ∃ X L N, Tests M a D X L N ∧ ∀ T U : GPanel C, T.code ∈ D → U.code ∈ D →
      ¬ Dispute X L N T.code U.code → Coherent T U := by
  have k := (v.steps B).1
  obtain ⟨_,_,_,l,x⟩ := (edge_duo B v dm h).both B k dm
  obtain ⟨_,_,_,u,y⟩ := (signal_duo B v s dm h).both B k dm
  obtain ⟨j,g⟩ := l.combine B (k.square B) dm u
  refine ⟨_,_,_,j,?_⟩
  intro T U i m n
  have e (W Z : GPanel C) (i : W.code ∈ D) (m : Z.code ∈ D) {z}
      (l : pair W.code z ∈ relation D (prod b b) (fun p z => EdgeChoice M p z true) →
        pair Z.code z ∈ relation D (prod b b) (fun p z => EdgeChoice M p z false) → False)
      (w : z ∈ prod W.d W.d) (u : z ∈ prod Z.d Z.d) (p : z ∈ W.e) : z ∈ Z.e := by
    have a := W.view.graph.edges_sub p
    by_contra k
    exact l (rel_mem.mpr ⟨i,a,(edge_choice_iff B W).mpr ⟨w,p⟩⟩)
      (rel_mem.mpr ⟨m,a,(edge_choice_iff B Z).mpr ⟨u,k⟩⟩)
  have c (W Z : GPanel C) (i : W.code ∈ D) (m : Z.code ∈ D) {j z a}
      (p : Paint W.r j a z) (q : BlockedAt Z.r j z) :
      Dispute (prod c b) (relation D (prod c b) (fun p z => SignalChoice M p z false))
        (relation D (prod c b) (fun p z => SignalChoice M p z true)) W.code Z.code := by
    have f := Paint.typed W.view.entries p
    have b := pair_mem_prod.mpr ⟨f.1,f.2.2⟩
    exact ⟨_,b,rel_mem.mpr ⟨i,b,(panel_signal_iff B W (t := true)).mpr ⟨_,p⟩⟩,
      rel_mem.mpr ⟨m,b,(panel_signal_iff B Z (t := false)).mpr q⟩⟩
  refine ⟨?_,fun _ _ _ p q => n (g _ i _ m (.inr (y _ i _ m (.inl (c T U i m p q))))),
    fun _ _ _ p q => n (g _ i _ m (.inr (y _ i _ m (.inr (c U T m i p q)))))⟩
  intro a r b' t u f
  have w := pair_mem_prod.mpr ⟨r,t⟩
  have z := pair_mem_prod.mpr ⟨u,f⟩
  have q := pair_mem_prod.mpr ⟨T.view.graph.1 r,T.view.graph.1 t⟩
  exact ⟨e T U i m (fun a b => n (g _ i _ m (.inl (x _ i _ m (.inl ⟨_,q,a,b⟩))))) w z,
    e U T m i (fun a b => n (g _ i _ m (.inl (x _ i _ m (.inr ⟨_,q,a,b⟩))))) z w⟩

include B v s in
theorem panel_separate (dm : D ∈ M) (h : PanelFamily C D) (u : AntichainIn C.graph D) :
    ∃ X L N, Tests M a D X L N ∧ ∀ T U : GPanel C, T.code ∈ D → U.code ∈ D →
      T.code ≠ U.code → ¬ Dispute X L N T.code U.code →
      ∀ z : P.locked.Conditions, pair z.val T.base ∈ P.locked.orderCode →
        pair z.val U.base ∈ P.locked.orderCode → False := by
  obtain ⟨_,_,_,t,a⟩ := panel_tests B v s dm h
  refine ⟨_,_,_,t,?_⟩
  intro T U i j n y z l m
  obtain ⟨g,k,o⟩ := panel_merge B v s (a T U i j y) l m
  exact n (congrArg Subtype.val (u.2 ⟨_,T.valid⟩ ⟨_,U.valid⟩ i j g k o))
end IU1634.Internal
