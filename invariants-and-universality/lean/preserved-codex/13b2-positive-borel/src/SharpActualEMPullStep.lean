import SharpActualEMLocalIff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A j v K W O Q C D E F S T : V.obj}
  {P H : V.obj → Prop} {G : SharpEMDecoder V}

/-- Restrict the tested later names, without changing the ambient frame. -/
theorem sharp_actual_em_step_subset (sub : ∀ i, P i → H i)
    (step : sharpEMNegativeStep G A W Q T H) : sharpEMNegativeStep G A W Q T P := by
  intro i pi n nw s t ls lt k kn down same
  have wide (t) (l : sharpEMFrameLater V W P i n t) : sharpEMFrameLater V W H i n t :=
    ⟨l.1,fun q qn => ⟨sub _ (l.2.1 _ qn).1,(l.2.1 _ qn).2⟩,l.2.2⟩
  exact step i (sub i pi) n nw s t (wide _ ls) (wide _ lt) k kn down same

/-- Restrict names and pull definedness back from a single actual cut.
The graph equivalences preserve the chosen least witnesses themselves. -/
theorem sharp_actual_em_pull_step (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A j K O C E S) (g : sharpEMCutFrame V A v W Q D F T)
    (jv : V.mem j v) (cl : sharpEMNegativeClosed G K W Q T)
    (sub : ∀ i, P i → H i)
    (step : sharpEMNegativeStep G A W Q T H) : sharpEMNegativeStep G A K O S P := by
  have kw := sharp_actual_em_cut_sub f g jv
  intro i pi n nw s t ls lt k kn down same a b am bm mv p d pc dc pd
  have wide (r) (l : sharpEMFrameLater V K P i n r) : sharpEMFrameLater V W H i n r :=
    ⟨⟨l.1.1,fun h hn => ⟨kw _ (l.1.2 _ hn).1,(l.1.2 _ hn).2⟩⟩,fun q qn => ⟨sub _ (l.2.1 _ qn).1,(l.2.1 _ qn).2⟩,l.2.2⟩
  have big := step i (sub _ pi) n nw s t (wide _ ls) (wide _ lt) k kn down same a b
    (sharp_em_map_widen am kw) (sharp_em_map_widen bm kw) mv p d pc dc pd
  have graph (u) (um : V.Map u V.omega K) :=
    exists_congr (sharp_actual_em_negative_graph G f g jv cl pc dc pd um)
  exact (graph a am).trans (big.trans (graph b bm).symm)

end IU13B2.Dyadic.InternalTree.Loom
