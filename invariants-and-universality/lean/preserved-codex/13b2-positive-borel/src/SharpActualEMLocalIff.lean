import SharpActualEMDepthDefect
import SharpActualEMLocalRanks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ b i j X K W O Q C D E F S T : V.obj}
  {H : V.obj → Prop} {G : SharpEMDecoder V} {ρ : V.obj → V.obj}
variable {R : V.obj}

/-- One graph in the upper cut's ambient model handles every lower
limit. Only its values at successor inputs need to be tested. -/
theorem SharpEMLocalRanks.iff_successor (ranks : SharpEMLocalRanks G A j W Q T R)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (li : ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    sharpEMNegativeClosed G K W Q T ↔
      ∀ c, V.mem (V.succ c) i → V.mem (V.app R (V.succ c)) (V.succ i) := by
  have read (z Y) (zi : V.mem z i) (level : relativeLast V (sharpMarkedDefBase V A) z Y) :=
    ranks.read _ _ _ _ zi ((V.mem_succ _ _).mpr (.inl ij)) level (sharp_actual_em_order_last f.1.2)
  constructor
  · intro ok c ci
    obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (ord_mem f.1.1 ci)
    have level := sharp_actual_em_order_last h.1.2
    exact (read _ _ ci level).mp ((sharp_actual_em_depth_all G f g ij li).mp ok _ _ ci level)
  intro test
  apply Classical.byContradiction
  intro no
  obtain ⟨c,b,X,bi,_,eq,x,bad,_⟩ := sharp_actual_em_first_depth G f g ij li no
  subst b
  exact bad ((read _ _ bi x).mpr (test _ bi))

end IU13B2.Dyadic.InternalTree.Loom
