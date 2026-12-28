import IU13BSlotsRow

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
theorem steps (lp : M.atPair L p x) (hq : M.mem q S) (w' : Leans M L H q x) :
    M.atPair R p q :=
  (h.compare p q (h.typed _ _ lp).1 hq).mpr (fun _ l => ⟨x,lp,w' _ l⟩)

include h g in
theorem directed (n : G.Nonempty) (hp : p ∈ Active M S L G) (hq : q ∈ Active M S L G) :
    ∃ r ∈ Active M S L G, M.atPair R r p ∧ M.atPair R r q := by
  obtain ⟨x,hx,sx⟩ := serves h g hp n
  obtain ⟨y,hy,sy⟩ := serves h g hq n
  obtain ⟨v,hv,vx,vy⟩ := g.dir _ hx _ hy
  obtain ⟨r,lr⟩ := h.covers _ (g.valid _ hv)
  exact ⟨r,⟨(h.typed _ _ lr).1,fun _ t => h.single _ _ _ lr t ▸ hv⟩,
    steps h lr hp.1 (fun _ t => h.values.2.2 _ _ _ vx (sx _ t)),
    steps h lr hq.1 (fun _ t => h.values.2.2 _ _ _ vy (sy _ t))⟩

end IU13B1.Slots
