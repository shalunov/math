import IU13BSlotsExact

namespace IU13B1.Slots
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

open IU13B1.PrefixFilter
variable {L O ρ η μ : M.obj}




variable (h : Table M S R U H L) (g : Induced M T U H G)

include h in
theorem cover (z : M.mem x U) (p : M.obj) :
    ∃ y, M.mem y U ∧ Leans M L H p y := by
  by_cases b' : ∃ y, M.atPair L p y
  · obtain ⟨y,ly⟩ := b'
    have y₀ := (h.typed _ _ ly).2
    exact ⟨_,y₀,fun _ ey => (h.single _ _ _ ly ey) ▸ h.values.1 _ y₀⟩
  exact ⟨_,z,fun _ l' => (b' ⟨_,l'⟩).elim⟩

include h in
theorem combine (B ρ : M.obj) :
    ∃ η, ∀ Z : Set M.obj, (∀ p ∈ Z, M.mem p B) → Induced M T U H (Pull M U ρ Z) →
       (Pull M U ρ Z).Nonempty → Pull M S η Z = Active M S L (Pull M U ρ Z) := by
  obtain ⟨η,rel⟩ := M.relate S B (push U (push ρ (push L (M.env H))))
    (fun s => ∃ y, M.mem y (s 2) ∧ M.atPair (s 3) y (s 1) ∧ Leans M (s 4) (s 5) (s 0) y)
    (by unfold Leans; int16410)
  refine ⟨η,?_⟩
  intro Z sub' g₀ ne
  ext p
  constructor
  · rintro ⟨hp,q,hq,eq⟩
    obtain ⟨y,uy,ey,ln⟩ := (rel.2 _ _ hp (sub' _ hq)).mp eq
    exact enter g₀ hp (x := y) ⟨uy,q,hq,ey⟩ ln
  intro hp
  obtain ⟨y,⟨uy,q,hq,ey⟩,ln⟩ := serves h g₀ hp ne
  exact ⟨hp.1,q,hq,(rel.2 _ _ hp.1 (sub' _ hq)).mpr ⟨y,uy,ey,ln⟩⟩

end IU13B1.Slots
