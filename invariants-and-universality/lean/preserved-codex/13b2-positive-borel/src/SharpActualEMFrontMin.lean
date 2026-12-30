import SharpActualEMFrontGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}

variable {G : SharpEMDecoder V}

/-- Global minimality over all prefixes, later names, assignments
and internal tuple lengths. Minimize the larger endpoint first. -/
structure SharpEMFrontMin (G : SharpEMDecoder V) (A Y W T j p : V.obj) : Prop where
  point : V.mem j Y
  code : V.mem p G.C
  earlier : ∀ l c, V.mem l Y → V.mem l j → V.mem c G.C → ¬ sharpEMFrontBad V A Y W T l c
  lower : ∀ c, V.mem c G.C → V.mem (V.app G.K c) (V.app G.K p) →
    ¬ sharpEMFrontBad V A Y W T j c

theorem sharp_actual_em_front_min (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ) (ord : ∀ x, V.mem x Y → V.Ordinal x ∧ V.mem γ x)
    (fail : ¬ sharpEMFrameGood V A W G.C T (fun u => V.mem u Y)) :
    ∃ j p, SharpEMFrontMin G A Y W T j p ∧ sharpEMFrontBad V A Y W T j p := by
  obtain ⟨R,rel⟩ := sharp_actual_em_front_graph V A Y W T G.C
  obtain ⟨N,hit⟩ := V.cut Y (push G.C (V.env R))
    (fun z => ∃ p, V.mem p (z 1) ∧ V.atPair (z 2) (z 0) p) (by int16410)
  change ∀ j, V.mem j N ↔ V.mem j Y ∧ ∃ p, V.mem p G.C ∧ V.atPair R j p at hit
  have ne : N ≠ V.empty := by
    intro e
    apply fail
    apply (sharp_actual_em_front_iff og ag ord).mpr
    intro j p jy pc bad
    exact V.laws.empty_spec _ (e ▸ (hit _).mpr ⟨jy,p,pc,(rel.2 _ _ jy pc).mpr bad⟩)
  obtain ⟨j,jn,least⟩ := V.laws.foundation N ne
  obtain ⟨jy,q,qc,jq⟩ := (hit _).mp jn
  obtain ⟨B,rank⟩ := V.cut V.omega (push G.C (push R (push j (V.env G.K))))
    (fun z => ∃ p, V.mem p (z 1) ∧ V.atPair (z 2) (z 3) p ∧ V.atPair (z 4) p (z 0))
    (by int16410)
  change ∀ r, V.mem r B ↔ V.mem r V.omega ∧
    ∃ p, V.mem p G.C ∧ V.atPair R j p ∧ V.atPair G.K p r at rank
  have qk := G.rank.2 _ qc
  obtain ⟨r,rb,mn⟩ := V.laws.foundation B
    (nonempty_set ((rank _).mpr ⟨qk.1,_,qc,jq,qk.2⟩))
  obtain ⟨_,p,pc,jp,pr⟩ := (rank _).mp rb
  rw [← map_at G.rank pr] at mn
  refine ⟨j,p,⟨jy,pc,?_,?_⟩,(rel.2 _ _ jy pc).mp jp⟩
  · intro l c ly lj cc bad
    exact least l lj ((hit _).mpr ⟨ly,c,cc,(rel.2 _ _ ly cc).mpr bad⟩)
  intro c cc lt bad
  have ck := G.rank.2 _ cc
  exact mn _ lt ((rank _).mpr ⟨ck.1,c,cc,(rel.2 _ _ jy cc).mpr bad,ck.2⟩)

theorem SharpEMFrontMin.before (mn : SharpEMFrontMin G A Y W T j p)
    (f : SharpEMFront V Y W i j n s t) (c a b : V.obj)
    (cc : V.mem c G.C) (lt : V.mem (V.app G.K c) (V.app G.K p))
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (pair : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h)) :
    V.atPair T c a ↔ V.atPair T c b :=
  Classical.byContradiction fun diff => mn.lower _ cc lt ⟨i,n,s,t,a,b,f,⟨am,bm,pair⟩,diff⟩

end IU13B2.Dyadic.InternalTree.Loom
