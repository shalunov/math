import IU13BStagesEvery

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


/-- L records the interpreted first name if it occurs. The empty
condition has no row. Distinct names may have the same interpreted value. -/
structure Table (M : ZFCModel.{0}) (S R U H L : M.obj) : Prop where
  order : Ordered M S R
  values : Ordered M U H
  typed : ∀ p x, M.atPair L p x → M.mem p S ∧ M.mem x U
  single : ∀ p x y, M.atPair L p x → M.atPair L p y → x = y
  covers : ∀ x, M.mem x U → ∃ p, M.atPair L p x
  compare : ∀ p q, M.mem p S → M.mem q S → (M.atPair R p q ↔
    ∀ x, M.atPair L q x → ∃ y, M.atPair L p y ∧ M.atPair H y x)

def Leans (M : ZFCModel.{0}) (L H p x : M.obj) :=
  ∀ y, M.atPair L p y → M.atPair H x y

def Active (M : ZFCModel.{0}) (S L : M.obj) (G : Set M.obj) : Set M.obj :=
  {p | M.mem p S ∧ ∀ x, M.atPair L p x → x ∈ G}

variable (h : Table M S R U H L) (g : Induced M T U H G)
include h g in
theorem serves (hp : p ∈ Active M S L G) (n : G.Nonempty) : ∃ x ∈ G, Leans M L H p x := by
  by_cases i' : ∃ x, M.atPair L p x
  · obtain ⟨x,xp⟩ := i'
    exact ⟨x,hp.2 _ xp,fun _ y => (h.single _ _ _ xp y) ▸ h.values.1 _ (g.valid _ (hp.2 _ xp))⟩
  obtain ⟨x,hx⟩ := n
  exact ⟨x,hx,fun _ j' => (i' ⟨_,j'⟩).elim⟩

include g in
theorem enter (hp : M.mem p S) (j' : x ∈ G) (s₀ : Leans M L H p x) :
    p ∈ Active M S L G :=
  ⟨hp,fun _ m' => g.up _ j' _ (s₀ _ m')⟩

end IU13B1.Slots
