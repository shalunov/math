import IU4102NativeSiblingFlip
import IU4102LockLabels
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
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}



theorem TreeAction.siblingsIff (_H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (xy : rel U k x y) (rt : rel U k r t) :
    Siblings w a L W k x r ↔ Siblings w a L W k y t := by
  constructor
  · intro sib l b
    by_cases lk : l ∈ k
    · by_cases bw : b ∈ w
      · obtain ⟨m,mb⟩ := per.ontoAt (trees.height.1 _ (per.types xy).1 _ lk) bw
        exact (per.parent k l x y m b xy mb).symm.trans
          ((sib l m).trans (per.parent k l r t m b rt mb))
      exact iff_of_false (fun h => bw (trees.parentType h).2.1)
        (fun h => bw (trees.parentType h).2.1)
    exact iff_of_false (fun h => lk (trees.parentType h).1)
      (fun h => lk (trees.parentType h).1)
  · intro sib l b
    by_cases lk : l ∈ k
    · by_cases bw : b ∈ w
      · obtain ⟨m,bm⟩ := per.defined (trees.height.1 _ (per.types xy).1 _ lk) bw
        exact (per.parent k l x y b m xy bm).trans
          ((sib l m).trans (per.parent k l r t b m rt bm).symm)
      exact iff_of_false (fun h => bw (trees.parentType h).2.1)
        (fun h => bw (trees.parentType h).2.1)
    exact iff_of_false (fun h => lk (trees.parentType h).1)
      (fun h => lk (trees.parentType h).1)

/-- Pull back the complete shared-label graph by conjugation, acting on
both its input label and output vertex. Output-only transport, as at
rank zero, need not preserve the parent fibre. -/
theorem SharedLabels.pullByAction (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (sh : SharedLabels w a L W k c True)
    (per : TreeAction w a L W U) :
    ∃ c', SharedLabels w a L W k c' True ∧
      ∀ x y, rel U k x y → (Incident c' x ↔ Incident c y) := by
  obtain ⟨R,act,inv⟩ := per.inverse H
  obtain ⟨h,kh⟩ := total act.family ka
  obtain ⟨f,kf⟩ := total per.family ka
  have invP := (typed act.family kh).2
  have fwdP := (typed per.family kf).2
  have back (m n : V) : val h m n ↔ rel U k n m := (act.readAt kh).symm.trans (inv _ _ _)
  have fwd (m n : V) : val f m n ↔ rel U k m n := (per.readAt kf).symm
  obtain ⟨g,gG,rg⟩ := payloadCompose H fwdP.1 sh.labels
  obtain ⟨c',gc,rc⟩ := payloadCompose H gG invP.1
  have inj' : inj c' := by
    intro i j x ix jx
    obtain ⟨s,is,sx⟩ := (rc _ _).mp ix
    obtain ⟨t,jt,tx⟩ := (rc _ _).mp jx
    cases invP.2.1 _ _ _ sx tx
    obtain ⟨l,il,ls⟩ := (rg _ _).mp is
    obtain ⟨m,jm,ms⟩ := (rg _ _).mp jt
    cases sh.single _ _ _ ls ms
    exact fwdP.2.1 _ _ _ il jm
  have inc (x y : V) (xy : rel U k x y) : Incident c' x ↔ Incident c y := by
    constructor
    · rintro ⟨r,rx⟩
      obtain ⟨s,rs,sx⟩ := (rc _ _).mp rx
      obtain ⟨t,_,ts⟩ := (rg _ _).mp rs
      exact ⟨t,(per.single ((back _ _).mp sx) xy) ▸ ts⟩
    rintro ⟨r,ry⟩
    obtain ⟨s,sr⟩ := per.ontoAt ka (typed sh.labels ry).1
    exact ⟨s,(rc _ _).mpr ⟨y,(rg _ _).mpr ⟨r,(fwd _ _).mpr sr,ry⟩,(back _ _).mpr xy⟩⟩
  have bank {anchor image : V} (am : rel U k anchor image) (P Q : V → Prop)
      (send : ∀ x y, rel U k x y → (P x ↔ Q y)) :
      emb (el w) (fun l => InFibre w a L W k image l ∧ Q l) →
        emb (el w) (fun l => InFibre w a L W k anchor l ∧ P l) := by
    rintro ⟨j,jg,jinj⟩
    have jW : maps j w w := by
      refine ⟨?_,jg.2⟩
      intro u ju
      obtain ⟨r,y,rw,good,rp⟩ := jg.1 u ju
      exact ⟨r,y,rw,good.1.1,rp⟩
    obtain ⟨ρ,gρ,rρ⟩ := payloadCompose H jW invP.1
    refine ⟨ρ,⟨?_,gρ.2⟩,?_⟩
    · intro u hu
      obtain ⟨r,x,rw,xw,rx⟩ := gρ.1 u hu
      obtain ⟨y,ry,yx⟩ := (rρ r x).mp ⟨u,hu,rx⟩
      have xy := (back _ _).mp yx
      have good := (typed jg ry).2
      exact ⟨r,x,rw,⟨⟨xw,(per.siblingsIff H trees am xy).mpr good.1.2⟩,
        (send x y xy).mpr good.2⟩,rx⟩
    intro r s x rx sx
    obtain ⟨m,rm,mx⟩ := (rρ _ _).mp rx
    obtain ⟨n,sn,nx⟩ := (rρ _ _).mp sx
    cases invP.2.1 _ _ _ mx nx
    exact jinj _ _ _ rm sn
  refine ⟨c',⟨gc,inj',?_,?_,fun h => (h trivial).elim,?_⟩,inc⟩
  · intro x y xy
    obtain ⟨s,xs,sy⟩ := (rc _ _).mp xy
    obtain ⟨t,xt,ts⟩ := (rg _ _).mp xs
    exact (per.siblingsIff H trees ((fwd _ _).mp xt) ((back _ _).mp sy)).mpr
      (sh.parent _ _ ts)
  · intro x xw
    obtain ⟨y,xy⟩ := per.defined ka xw
    exact bank xy (Incident c') (Incident c) inc (sh.common _ (per.types xy).2.2)
  intro _ x xw
  obtain ⟨y,xy⟩ := per.defined ka xw
  exact bank xy (fun x => ¬ Incident c' x) (fun y => ¬ Incident c y)
    (fun x y xy => not_congr (inc x y xy)) (sh.other trivial _ (per.types xy).2.2)

#print axioms SharedLabels.pullByAction
end IU4102.Native
