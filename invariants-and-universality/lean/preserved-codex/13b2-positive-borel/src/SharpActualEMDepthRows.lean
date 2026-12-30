import SharpActualEMFailurePrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j X K W O Q R C D E F S T N : V.obj}

/-- Separate the input level X from the proposed return level K.
Only actual decoded quantifiers contribute. -/
def sharpEMDepthRows (G : SharpEMDecoder V) (X K W Q T : V.obj) : Prop :=
  ∀ p d g y, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
    V.Map g V.omega X → sharpEMLeastFailure V W Q T d g y → V.mem y K

/-- Named returns are independent of the higher tail cap once the input
level lies below both caps. The return set need not be a level. -/
theorem sharp_actual_em_depth_rows_agree (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (closed : sharpEMNegativeClosed G K W Q T)
    (xk : V.sub X K) (Y : V.obj) :
    sharpEMDepthRows G X Y K O S ↔ sharpEMDepthRows G X Y W Q T := by
  constructor
  · intro h p d a y pc dc pd am fail
    exact h _ _ _ _ pc dc pd am
      ((sharp_actual_em_negative_graph G f g ij closed pc dc pd (sharp_em_map_widen am xk) y).mpr fail)
  · intro h p d a y pc dc pd am fail
    exact h _ _ _ _ pc dc pd am
      ((sharp_actual_em_negative_graph G f g ij closed pc dc pd (sharp_em_map_widen am xk) y).mp fail)

/-- The decoder's terminal graph serves as a set parameter for internal
separation of the eligible depths. -/
def sharpEMDepthTest (V : ZFCModel.{0}) (C Bdy X K W Row : V.obj) : Prop :=
  ∀ p d a z, V.mem p C → V.mem d C → V.atPair Bdy p d → V.Map a V.omega X →
    z = V.ordered d a → (∀ x, V.mem x K → V.atPair Row z x) →
    ∀ y, V.mem y W → V.atPair Row z y

theorem sharp_actual_em_depth_test (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i (V.succ j)) (xw : V.sub X W)
    {Entry P : V.obj} (reader : SharpEMReads G W A F N Entry T R P) :
    sharpEMDepthRows G X K W Q T ↔ sharpEMDepthTest V G.C G.Bdy X K W R := by
  obtain ⟨kw,_,prior⟩ := sharp_actual_em_canonical_prior f.1.1 g.1.1 ij f.1.2 g.1.2
  constructor
  · rintro h p d a z pc dc pd am rfl old y yw
    have aw := sharp_em_map_widen am xw
    apply (reader.inst _ _ _ dc aw yw).mpr
    apply Classical.byContradiction
    intro no
    obtain ⟨x,bad⟩ := sharp_actual_em_least_failure G g dc aw ⟨y,yw,no⟩
    exact bad.2.1 ((reader.inst _ _ _ dc aw bad.1).mp (old _ (h _ _ _ _ pc dc pd am bad)))
  intro h p d a y pc dc pd am fail
  have aw := sharp_em_map_widen am xw
  apply Classical.byContradiction
  intro out
  apply fail.2.1
  refine (reader.inst _ _ _ dc aw fail.1).mp (h p d a _ pc dc pd am rfl ?_ y fail.1)
  intro x xk
  apply (reader.inst _ _ _ dc aw (kw _ xk)).mpr
  apply Classical.byContradiction
  intro bad
  rcases fail.2.2 _ (kw _ xk) bad with e|yx
  · exact out (e.symm ▸ xk)
  have wo := (sharp_actual_em_canonical_initial g.1.1 g.1.2 g.1.1
    (.inl rfl) (sharp_actual_em_order_last g.1.2)).2.1
  exact wo.1 _ _ (kw _ xk) fail.1 (prior _ _ xk fail.1 out) yx

end IU13B2.Dyadic.InternalTree.Loom
