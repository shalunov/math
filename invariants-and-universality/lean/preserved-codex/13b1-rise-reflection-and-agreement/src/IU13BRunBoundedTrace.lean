import IU13BTraceReport
import IU13BRunSpaces

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B2.Dyadic.FirstTrace TraceName
variable {J : V.obj}

theorem below_compose {O : IU11121.Forcing.Order V.toSets} (M : Presentation O)
    {I : Set V.obj} (g : Generic O I)
    {O' : IU11121.Forcing.Order V.toSets} (N : Presentation O')
    (h : Generic O' G) (b : G = segment V I Q) :
    ∃ j : Inclusion (extension N h) (extension M g),
      (∀ x, j.j ((checkInclusion N h).j x) = (checkInclusion M g).j x) ∧
      (∀ t, (extension M g).mem t (j.j (filterObj N h)) ↔ (extension M g).mem t (filterObj M g) ∧
        (extension M g).mem t ((checkInclusion M g).j Q)) ∧
      ∀ x, j.j (h.name x) =
        interpret (extension M g) (j.j (filterObj N h)) ((checkInclusion M g).j x) := by
  subst G
  exact segment_inclusion M g N h

theorem commute_real {K E J : ZFCModel.{0}} (v : Inclusion V E)
    (m : Inclusion V K) (n : Inclusion V J) (e : Inclusion K E)
    (l : Inclusion J E) (u : Inclusion K J)
    (k : ∀ x, e.j (m.j x) = v.j x) (b : ∀ x, l.j (n.j x) = v.j x)
    (c : ∀ x, u.j (m.j x) = n.j x) (x) (hx : real K x) : l.j (u.j x) = e.j x := by
  apply tape_eq v n l b (real_image e hx) (real_image u hx)
  intro i _
  exact ((show E.mem (v.j i) (e.j x) ↔ K.mem (m.j i) x by rw [←k,e.mem]).trans
    (show J.mem (n.j i) (u.j x) ↔ K.mem (m.j i) x by rw [←c,u.mem]).symm)

end IU13B1.RealRun
