import IU13BNativePayoffStageScan
import RiseNormalize
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

/-- All path tests on the original branch compare numeric code labels.
The tables are generated from the actual original d, not arbitrary
answers about the branch. -/
theorem native_payoff_word_bank (V : ZFCModel.{0}) (F d : V.obj) :
    ∃ P L R B, V.Product V.omega V.omega P ∧
      V.Rel V.omega V.omega L (fun c n => ∃ s, V.mem s F ∧ V.atPair d s c ∧ V.Map s n V.omega) ∧
      V.Rel V.omega P R (fun c p => ∃ s i z, V.mem s F ∧ V.atPair d s c ∧
        p = V.ordered i z ∧ V.atPair s i z) ∧
      V.Rel V.omega V.omega B (fun c b => ∃ s t, V.mem s F ∧ V.mem t F ∧
        V.atPair d s c ∧ V.atPair d t b ∧ V.sub s t) := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨L,l⟩ := V.relate V.omega V.omega (push F (push d (V.env V.omega)))
    (fun a => ∃ s, V.mem s (a 2) ∧ V.atPair (a 3) s (a 0) ∧ V.Map s (a 1) (a 4)) (by
      have mf (i j k : Nat) : V.D (fun s => V.Map (s i) (s j) (s k)) := by
        obtain ⟨_,g⟩ := IU13B2.Dyadic.InternalTree.Rise.graph_mapF i j k
        exact ⟨_,g V⟩
      apply D.some
      apply D.both
      · sets16410
      apply D.both
      · sets16410
      apply mf)
  obtain ⟨R,r⟩ := V.relate V.omega P (push F (V.env d))
    (fun a => ∃ s i z, V.mem s (a 2) ∧ V.atPair (a 3) s (a 0) ∧
      a 1 = V.ordered i z ∧ V.atPair s i z) (by sets16410)
  obtain ⟨B,b⟩ := V.relate V.omega V.omega (push F (V.env d))
    (fun a => ∃ s t, V.mem s (a 2) ∧ V.mem t (a 2) ∧
      V.atPair (a 3) s (a 0) ∧ V.atPair (a 3) t (a 1) ∧ V.sub s t) (by sets16410)
  exact ⟨P,L,R,B,p,l,r,b⟩

end IU13B1.Skipped
