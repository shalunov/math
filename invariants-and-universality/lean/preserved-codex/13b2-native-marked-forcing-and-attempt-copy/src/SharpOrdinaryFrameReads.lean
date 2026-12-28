import SharpOrdinaryFormulaParser
import SharpRootFrameMatching
import SharpRelativization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpProgramCode (V : ZFCModel.{0}) (e k : V.obj) (i : Nat) : V.obj :=
  V.ordered (V.ordered e k) (sharpTag V i)

def sharpExternalEnv (V : ZFCModel.{0}) (g : V.obj) : Nat → V.obj :=
  fun n => V.app g (sharpTag V n)

theorem sharp_external_env_push (V : ZFCModel.{0}) {U g f x : V.obj}
    (hg : V.Map g V.omega U) (hf : V.Map f V.omega U)
    (h : sharpAssignmentPush V g f x) :
    sharpExternalEnv V f = push x (sharpExternalEnv V g) := by
  funext n
  cases n with
  | zero => exact map_at hf h.1
  | succ n =>
    exact map_at hf (h.2 _ _ _ (sharp_tag_natural V n) rfl
      (hg.2 _ (sharp_tag_natural V n)).2)

theorem sharp_program_atom_read (V : ZFCModel.{0}) {C e k R : V.obj}
    (i t : Nat) (f : Formula)
    (H : ∀ t j, (sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
        (a,i,b) ∈ sharpFormulaReads i f ∧ t = sharpTag V a ∧ j = sharpTag V b))
    (hc : V.mem (sharpProgramCode V e k i) C)
    (hr : V.Rel C V.omega R (sharpRootRead V (sharpTag V t)))
    (j : V.obj) :
    V.atPair R (sharpProgramCode V e k i) j ↔
      ∃ n, (t,i,n) ∈ sharpFormulaReads i f ∧ j = sharpTag V n := by
  have cv (hj : V.mem j V.omega) := (hr.2 _ _ hc hj).trans
    ((sharp_literal_root_read V e k (sharpTag V i) (sharpTag V t) j).trans
      (H (sharpTag V t) j))
  constructor
  · intro h
    obtain ⟨a,b,hb,ta,jb⟩ := (cv (sharp_rel_bound_cross hr h).2).mp h
    have eq := sharp_tag_injective V ta
    subst a
    exact ⟨b,hb,jb⟩
  · rintro ⟨b,hb,rfl⟩
    exact (cv (sharp_tag_natural V b)).mpr ⟨t,b,hb,rfl,rfl⟩

theorem sharp_program_child_read (V : ZFCModel.{0}) {C e k R : V.obj}
    (i t : Nat) (f : Formula)
    (H : ∀ t j, (sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
        (a,i,b) ∈ sharpFormulaReads i f ∧ t = sharpTag V a ∧ j = sharpTag V b))
    (hc : V.mem (sharpProgramCode V e k i) C)
    (hr : V.Rel C C R (sharpChildRead V (sharpTag V t)))
    (j : V.obj) :
    V.atPair R (sharpProgramCode V e k i) j ↔
      ∃ n, (t,i,n) ∈ sharpFormulaReads i f ∧ j = sharpProgramCode V e k n ∧ V.mem j C := by
  constructor
  · intro h
    have hj := (sharp_rel_bound_cross hr h).2
    obtain ⟨u,eq,rd⟩ := (sharp_literal_child_read V e k (sharpTag V i) (sharpTag V t) j).mp
      ((hr.2 _ _ hc hj).mp h)
    obtain ⟨a,b,hb,ta,rfl⟩ := (H _ _).mp rd
    have ae := sharp_tag_injective V ta
    subst a
    exact ⟨b,hb,eq,hj⟩
  · rintro ⟨b,hb,rfl,hj⟩
    apply (hr.2 _ _ hc hj).mpr
    exact (sharp_literal_child_read V e k (sharpTag V i) (sharpTag V t) _).mpr
      ⟨_,rfl,(H _ _).mpr ⟨t,b,hb,rfl,rfl⟩⟩
end IU13B2.Dyadic.InternalTree.Loom
