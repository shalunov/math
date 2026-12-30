import SharpLiteralDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- A node of a partial selector is the actual pair of a code and an
assignment. Every entry of the assignment must belong to the hull. -/
def sharpEMSelectorClosed (V : ZFCModel.{0}) (D F H : V.obj) : Prop :=
  ∀ c g, V.Map g V.omega H → V.mem (V.ordered c g) D →
    V.mem (V.app F (V.ordered c g)) H

/-- The graph presentation exposes all parameters to internal Separation. -/
def sharpEMSelectorGraphClosed (V : ZFCModel.{0}) (om D F H : V.obj) : Prop :=
  ∀ c g i x, V.Map g om H → i = V.ordered c g → V.mem i D →
    V.atPair F i x → V.mem x H

theorem sharp_em_selector_graph_closed_def (V : ZFCModel.{0}) (om d f h : Nat) :
    V.D (fun s => sharpEMSelectorGraphClosed V (s om) (s d) (s f) (s h)) := by
  unfold sharpEMSelectorGraphClosed
  apply D.every
  apply D.every
  apply D.every
  apply D.every
  exact (D.graph V 2 (om+4) (h+4)).imp ((D.orderedEq V 1 3 2).imp
    ((D.atom V 1 (d+4)).imp ((D.atPair V (f+4) 1 0).imp (D.atom V 0 (h+4)))))

theorem sharp_em_selector_graph_closed_iff {U D F : V.obj} (fm : V.Map F D U) (H : V.obj) :
    sharpEMSelectorGraphClosed V V.omega D F H ↔ sharpEMSelectorClosed V D F H := by
  constructor
  · intro h c g gm nd
    exact h c g _ _ gm rfl nd (fm.2 _ nd).2
  · rintro h c g i x gm rfl nd edge
    rw [← map_at fm edge]
    exact h c g gm nd

/-- Separate the intersection of all internally represented supersets of
the seed closed under both selectors. The two domains may be different.
An assignment valued in the intersection works unchanged in every such
superset, even when the model's omega is nonstandard. -/
theorem sharp_actual_em_least_hull_pair {U Z D F D' F' : V.obj}
    (seed : V.sub Z U) (fm : V.Map F D U) (fm' : V.Map F' D' U) :
    ∃ H, V.sub Z H ∧ V.sub H U ∧ sharpEMSelectorClosed V D F H ∧
      sharpEMSelectorClosed V D' F' H ∧
      ∀ K, V.sub Z K → sharpEMSelectorClosed V D F K →
        sharpEMSelectorClosed V D' F' K → V.sub H K := by
  let w := push Z (push V.omega (push D (push F (push D' (V.env F')))))
  obtain ⟨H,cutH⟩ := V.cut U w (fun s => ∀ K, V.sub (s 1) K →
    sharpEMSelectorGraphClosed V (s 2) (s 3) (s 4) K →
    sharpEMSelectorGraphClosed V (s 2) (s 5) (s 6) K → V.mem (s 0) K) (by
      apply ZFCModel.D.every
      exact (ZFCModel.D.sub V 2 0).imp ((sharp_em_selector_graph_closed_def V 3 4 5 0).imp
        ((sharp_em_selector_graph_closed_def V 3 6 7 0).imp (ZFCModel.D.atom V 1 0))))
  change ∀ x, V.mem x H ↔ V.mem x U ∧ ∀ K, V.sub Z K →
    sharpEMSelectorGraphClosed V V.omega D F K →
    sharpEMSelectorGraphClosed V V.omega D' F' K → V.mem x K at cutH
  have read (x : V.obj) : V.mem x H ↔ V.mem x U ∧ ∀ K, V.sub Z K →
      sharpEMSelectorClosed V D F K → sharpEMSelectorClosed V D' F' K → V.mem x K :=
    (cutH x).trans (and_congr Iff.rfl (forall_congr' fun K => imp_congr Iff.rfl
      (imp_congr (sharp_em_selector_graph_closed_iff fm K)
        (imp_congr (sharp_em_selector_graph_closed_iff fm' K) Iff.rfl))))
  have least (K : V.obj) (zk : V.sub Z K) (k : sharpEMSelectorClosed V D F K)
      (k' : sharpEMSelectorClosed V D' F' K) : V.sub H K :=
    fun x xh => ((read x).mp xh).2 K zk k k'
  have widen (g K : V.obj) (gm : V.Map g V.omega H) (hk : V.sub H K) :
      V.Map g V.omega K :=
    ⟨gm.1,fun i io => ⟨hk _ (gm.2 i io).1,(gm.2 i io).2⟩⟩
  refine ⟨H,fun z zz => (read z).mpr ⟨seed z zz,fun _ zk _ _ => zk z zz⟩,
    fun x xh => ((read x).mp xh).1,?_,?_,least⟩
  · intro c g gm nd
    exact (read _).mpr ⟨(fm.2 _ nd).1,fun K zk k k' =>
      k c g (widen g K gm (least K zk k k')) nd⟩
  · intro c g gm nd
    exact (read _).mpr ⟨(fm'.2 _ nd).1,fun K zk k k' =>
      k' c g (widen g K gm (least K zk k k')) nd⟩

theorem sharp_actual_em_least_hull {U Z D F : V.obj}
    (seed : V.sub Z U) (fm : V.Map F D U) :
    ∃ H, V.sub Z H ∧ V.sub H U ∧ sharpEMSelectorClosed V D F H ∧
      ∀ K, V.sub Z K → sharpEMSelectorClosed V D F K → V.sub H K := by
  obtain ⟨H,zh,hu,closed,_,least⟩ := sharp_actual_em_least_hull_pair seed fm fm
  exact ⟨H,zh,hu,closed,fun K zk k => least K zk k k⟩

end IU13B2.Dyadic.InternalTree.Loom
