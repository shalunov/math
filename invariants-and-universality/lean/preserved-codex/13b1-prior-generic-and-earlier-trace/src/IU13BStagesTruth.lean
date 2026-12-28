import IU13BStagesInduced

namespace IU13B1.PrefixFilter
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate


theorem avoided {Q : Certificate.Env M → Prop} (u' : Absolute M Q) :
    Absolute M (fun s => ¬ Q s) := by
  obtain ⟨φ,sem,ab⟩ := u'
  exact ⟨.imp φ .bot,fun s => not_congr (sem s),
    fun T tr s m' => not_congr (ab T tr s m')⟩

theorem alternative {Q J' : Certificate.Env M → Prop} (u' : Absolute M Q)
    (v' : Absolute M J') : Absolute M (fun s => Q s ∨ J' s) := by
  apply (avoided ((avoided u').both (avoided v'))).congr
  intro s
  exact (not_congr (not_or (p := Q s) (q := J' s))).symm.trans not_not

theorem terminal (M : ZFCModel.{0}) (E p : Nat)
    {Q : Certificate.Env M → M.obj → Prop}
    (val₀ : Absolute M (fun s => Q (fun i => s (i+1)) (s 0))) :
    Absolute M (fun s => ∀ x, M.atPair (s E) x (s p) → ¬ Q s x) := by
  have a' : Absolute M (fun s => ∃ x, M.atPair (s E) x (s p) ∧ Q s x) := by
    apply Absolute.some ((edge M (E+1) 0 (p+1)).both val₀)
    exact fun _ tr _ m' _ e' => (entry_inside tr (m' E) e'.1).1
  exact (avoided a').congr fun _ => not_exists.trans (forall_congr' fun _ => not_and)

theorem abs_decision (M : ZFCModel.{0}) (E R π X p : Nat) :
    Absolute M (fun s => Decision M (s E) (s R) (s π) (s X) (s p)) := by
  unfold Decision
  apply Absolute.both
  · apply alternative (atom M p X)
    apply terminal
    exact atom M 0 (X+1)
  apply Absolute.some
  · apply Absolute.both (edge M (π+1) (p+1) 0)
    apply alternative (edge M (R+1) 0 (X+1))
    apply terminal
    exact edge M (R+2) 0 (X+2)
  exact fun _ tr _ m' _ e' => (entry_inside tr (m' π) e'.1).2

end IU13B1.PrefixFilter
