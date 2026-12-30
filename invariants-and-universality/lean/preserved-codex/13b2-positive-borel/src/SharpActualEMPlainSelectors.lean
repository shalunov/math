import SharpActualEMTupleTrial
import SharpActualEMPrefixAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A v W Q D F T γ i n s t a b m x : V.obj}
  {P : V.obj → Prop}
variable {d : V.obj}

/-- Copy an actual failed trial on the entire visible internal prefix,
then minimize in the original canonical order. -/
theorem sharp_actual_em_plain_forward (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A v W Q D F T)
    (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem γ z ∧ V.mem z v ∧
      ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h))
    (dc : V.mem d G.C) (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (has : ∃ x, sharpEMLeastFailure V W Q T d a x) : ∃ y, sharpEMLeastFailure V W Q T d b y := by
  obtain ⟨x,fail⟩ := has
  obtain ⟨m,mw,_,copy⟩ := sharp_actual_em_prefix_atoms G dc
  have atom := sharp_actual_em_tuple_atoms og ag
    (fun z pz => ⟨(ord z pz).1,(ord z pz).2.1⟩) pi (ord_mem V.omega_ord nw) ls lt mv
  obtain ⟨y,yw,mark,trial⟩ :=
    sharp_actual_em_tuple_trial f lv og ag ord pi nw ls lt am bm mv mw fail.1
  have eq := copy _ _ _ _ _ _ _ _ _ f.2 qf am bm atom fail.1 yw mark trial
  exact sharp_actual_em_least_failure G f dc bm ⟨y,yw,fun yes => fail.2.1 (eq.mpr yes)⟩

/-- Every prescribed pair of internally finite tuples is covered,
including simultaneous changes in arbitrarily many coordinates. -/
theorem sharp_actual_em_plain_selectors (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A v W Q D F T)
    (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem γ z ∧ V.mem z v ∧
      ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h))
    (dc : V.mem d G.C) (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    : ((∃ x, sharpEMLeastFailure V W Q T d a x) ↔ ∃ y, sharpEMLeastFailure V W Q T d b y) :=
  ⟨sharp_actual_em_plain_forward G f lv og ag ord pi nw ls lt am bm mv dc qf,
    sharp_actual_em_plain_forward G f lv og ag ord pi nw lt ls bm am
      (sharp_actual_em_tuple_symm mv) dc qf⟩

end IU13B2.Dyadic.InternalTree.Loom
