import IU4102MiddleParts
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}

theorem AddressTrees.middleGrid (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (i : V) : ∃ p₀ p₁, CrossProjections w a L W i p₀ p₁ := by
  obtain ⟨I,z,o,num⟩ := pairNumberingExists H trees.nats ad
  obtain ⟨f,g,gf,gg,both'⟩ := numberProjections H num
  obtain ⟨r,fr⟩ := trees.lift H i gf
  obtain ⟨s,gs⟩ := trees.lift H i gg
  obtain ⟨π,_,bank⟩ := trees.richRosters H ad i
  obtain ⟨p₀,g₀,r₀⟩ := payloadCompose H bank.project fr.slots
  obtain ⟨p₁,g₁,r₁⟩ := payloadCompose H bank.project gs.slots
  have cross (m n : V) (mw : m ∈ w) (nw : n ∈ w) (mn : Siblings w a L W i m n) :
      emb (el w) (fun l => val p₀ l m ∧ val p₁ l n) := by
    obtain ⟨d,dw,md⟩ := trees.digit (i := i) mw
    obtain ⟨e,ew,ne⟩ := trees.digit (i := i) nw
    obtain ⟨b,bw,bd,be⟩ := both' d e dw ew
    obtain ⟨t,tw,mt,tb⟩ := trees.fibreOnto (i := i) H mw bw
    have tm := (trees.liftRead fr tw tb md mw mt.symm).mpr bd
    have tn := (trees.liftRead gs tw tb ne nw (mt.symm.trans mn)).mpr be
    obtain ⟨v,gv,iv⟩ := bank.many t tw
    exact ⟨v,retype gv fun _ l vl => ⟨(r₀ l m).mpr ⟨t,(typed gv vl).2,tm⟩,
      (r₁ l n).mpr ⟨t,(typed gv vl).2,tn⟩⟩,iv⟩
  have bothAt (m : V) (mw : m ∈ w) : ∃ l, val p₀ l m ∧ val p₁ l m := by
    obtain ⟨v,gv,_⟩ := cross m m mw mw Siblings.refl
    obtain ⟨l,ml⟩ := total gv mw
    exact ⟨l,(typed gv ml).2⟩
  refine ⟨p₀,p₁,⟨g₀,?_,?_,fun no => (no trivial).elim,?_⟩,
    ⟨g₁,?_,?_,fun no => (no trivial).elim,?_⟩,cross⟩
  · intro m mw
    obtain ⟨l,ok,_⟩ := bothAt m mw
    exact ⟨l,ok⟩
  · intro l m lm
    obtain ⟨t,lt,tm⟩ := (r₀ l m).mp lm
    exact (bank.projectParent l t lt).trans (fr.together tm)
  · intro _ m mw
    obtain ⟨v,gv,iv⟩ := cross m m mw mw Siblings.refl
    exact ⟨v,retype gv fun _ _ vl => (typed gv vl).2.1,iv⟩
  · intro m mw
    obtain ⟨l,_,ok⟩ := bothAt m mw
    exact ⟨l,ok⟩
  · intro l m lm
    obtain ⟨t,lt,tm⟩ := (r₁ l m).mp lm
    exact (bank.projectParent l t lt).trans (gs.together tm)
  · intro _ m mw
    obtain ⟨v,gv,iv⟩ := cross m m mw mw Siblings.refl
    exact ⟨v,retype gv fun _ _ vl => (typed gv vl).2.2,iv⟩


end IU4102.Native
