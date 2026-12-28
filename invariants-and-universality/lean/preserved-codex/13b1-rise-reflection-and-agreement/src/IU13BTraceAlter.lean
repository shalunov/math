import IU13BTraceOrigin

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

/-- Enlarge a genuine first assignment with the stem and commitments
unchanged. Pull its exceptional set through the empty-cut inclusion. -/
theorem alter {N : ZFCModel.{0}} (e : Inclusion M N) (onto : Function.Surjective e.j)
    {A : Stock N} {u : N.obj} (hv : Triple A u) :
    ∃ B, M.AtMost B M.omega ∧ M.sub B (IU13B2.Dyadic.C M) ∧
      ∀ x y, real M x → real M y → ¬ M.mem x B →
      ∃ b d, Refines (tripleOrder A) (N.ordered b d) u ∧ N.atPair b (e.j x) (e.j y) := by
  obtain ⟨p,a,h,m,l,rfl⟩ := hv
  obtain ⟨D,c,k⟩ := h.2.2.1
  obtain ⟨B,rfl⟩ := onto D
  refine ⟨B,(IU13B1.Transport.atMost e onto _ _).mp ?_,?_,?_⟩
  · rwa [e.natural]
  · intro x m
    obtain ⟨y,w⟩ := (k _).mp ((e.mem _ _).mpr m)
    have s := (IU13B2.Dyadic.inputs h w).1
    change N.mem (e.j x) (N.power N.omega) at s
    rw [←e.natural,IU13B1.Transport.power e onto] at s
    exact (e.mem _ _).mp s
  intro x y hx hy n
  obtain ⟨b,r,w⟩ := IU13B2.Dyadic.single h (real_image e hx) (real_image e hy)
    (fun l => n ((e.mem _ _).mp ((k _).mpr l)))
  exact ⟨b,a,lower_first ⟨p,a,h,m,l,rfl⟩ r,w⟩

end IU13B1.TraceName
