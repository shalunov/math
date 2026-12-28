import IU13BSlotsRefine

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

def Images (M : ZFCModel.{0}) (T S U H L : M.obj) :=
  ∀ X, M.mem X T → ∃ D, M.mem D T ∧ ∀ y,
    M.mem y D ↔ M.mem y U ∧ ∃ p, M.mem p S ∧ M.mem p X ∧ Leans M L H p y

include h g in
theorem induces (n : G.Nonempty) (sep : Images M T S U H L) :
    Induced M T S R (Active M S L G) := by
  refine ⟨fun _ hp => hp.1,?_,fun _ hp _ hq => directed h g n hp hq,?_⟩
  · intro p hp q eq
    have sq := (h.order.2.1 _ _ eq).2
    refine ⟨sq,?_⟩
    intro x hx
    obtain ⟨y,hy,m'⟩ := (h.compare _ _ hp.1 sq).mp eq x hx
    exact g.up _ (hp.2 _ hy) _ m'
  intro X hx
  obtain ⟨D,hd,j'⟩ := sep X hx
  obtain ⟨x,i',a'|b'⟩ := g.resolves _ hd
  · obtain ⟨_,p,hp,xp,lp⟩ := (j' _).mp a'
    exact ⟨p,enter g hp i' lp,.inl xp⟩
  obtain ⟨p,lp⟩ := h.covers _ (g.valid _ i')
  have sp := (h.typed _ _ lp).1
  refine ⟨p,⟨sp,fun _ m' => h.single _ _ _ lp m' ▸ i'⟩,.inr ?_⟩
  intro q eq xq
  have sq := (h.order.2.1 _ _ eq).1
  obtain ⟨y,ly,yx⟩ := (h.compare q p sq sp).mp eq _ lp
  have ty := (h.typed _ _ ly).2
  apply b' y yx
  apply (j' _).mpr
  exact ⟨ty,q,sq,xq,fun _ m' => h.single _ _ _ ly m' ▸ h.values.1 _ ty⟩

end IU13B1.Slots
