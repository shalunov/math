import IU13BStretchExact

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


variable (v₀ : Projection M C E S R π)

variable {B' L' H' : N.obj} (v' : Fibre ι C E π G B' L') (g : Induced M T S R G)
    (cp : Closed M T C E S R π)

include v₀ cp g in
theorem prolong (enum : M.Equinum M.omega T) (sub : M.sub S T)
    (vis : Visible ι I G) (ht : M.mem t C) (it : M.app π t ∈ G) :
    ∃ J Z, Visible ι J Z ∧ Induced M T C E Z ∧ t ∈ Z ∧ Image M R π Z G := by
  obtain ⟨w,k'⟩ := agenda enum sub C E R π
  obtain ⟨B',L',v'⟩ := v₀.quotient vis
  obtain ⟨H,h'⟩ := Fibre.run v₀ v' g cp k' ht it
  exact ⟨H,Fibre.exact_filter v₀ v' g k' h'⟩

theorem Image.then_order {R' S' π' α : M.obj} {Y' : Set M.obj}
    (i' : Image M R π Z G) (j' : Image M R' π' G Y')
    (a' : Projection M S R S' R' π') (b' : M.Map π C S)
    (eq : ∀ x, M.mem x C → M.app α x = M.app π' (M.app π x))
    (hz : ∀ x ∈ Z, M.mem x C) : Image M R' α Z Y' := by
  intro s
  rw [j']
  constructor
  · rintro ⟨q,hq,tq⟩
    obtain ⟨p,hp,rp⟩ := (i' _).mp hq
    refine ⟨p,hp,?_⟩
    rw [eq _ (hz _ hp)]
    exact a'.below.2.2 _ _ _ (a'.mono _ _ rp) tq
  rintro ⟨p,hp,rp⟩
  rw [eq _ (hz _ hp)] at rp
  exact ⟨_,(i' _).mpr ⟨_,hp,a'.above.1 _ (b'.2 _ (hz _ hp)).1⟩,rp⟩

end IU13B1.Stretch
