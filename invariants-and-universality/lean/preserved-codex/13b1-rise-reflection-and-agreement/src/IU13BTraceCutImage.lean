import IU13BTraceFree
import IU13BTraceExactGraph
import RiseLocalization

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

theorem nest {O : Order M.toSets} (N : Presentation O) {I : Set M.obj}
    (w : I = segment M G Q) (h : Generic O I) :
    ∃ j : Inclusion (extension N h) (extension L g),
      ∀ x, j.j ((checkInclusion N h).j x) = (checkInclusion L g).j x := by
  subst I
  obtain ⟨j,k,_⟩ := segment_inclusion L g N h
  exact ⟨j,k⟩

theorem tape_eq {E U : ZFCModel.{0}} (e : Inclusion M E) (u : Inclusion M U)
    (j : Inclusion U E) (l : ∀ x, j.j (u.j x) = e.j x)
    {x : E.obj} {y : U.obj} (x₀ : real E x) (y₀ : real U y)
    (k : ∀ i, M.mem i M.omega → (E.mem (e.j i) x ↔ U.mem (u.j i) y)) : j.j y = x := by
  have s := (E.laws.power_spec _ _).mp (real_image j y₀)
  have t := (E.laws.power_spec _ _).mp x₀
  apply E.laws.ext
  intro z
  by_cases m : E.mem z E.omega
  · obtain ⟨i,h,rfl⟩ := (digit e _).mp m
    exact (show E.mem (e.j i) (j.j y) ↔ U.mem (u.j i) y by
      rw [←l,j.mem]).trans (k i h).symm
  exact ⟨fun q => (m (s _ q)).elim,fun q => (m (t _ q)).elim⟩

theorem nonzero_bound (i : M.mem a M.omegaOne) :
    ∃ b, M.mem b M.omegaOne ∧ M.mem M.empty b ∧ M.sub a b := by
  have o := M.laws.omegaOne_spec.1.1
  have w := M.laws.omegaOne_spec.2.1
  rcases ord_compare (ord_mem o i) (ord_mem o w) with u|u
  · exact ⟨a,i,u _ M.laws.infinity.1.1,fun _ h => h⟩
  exact ⟨_,w,M.laws.infinity.1.1,(ord_mem o w).1 _ u⟩

end IU13B1.TraceName
