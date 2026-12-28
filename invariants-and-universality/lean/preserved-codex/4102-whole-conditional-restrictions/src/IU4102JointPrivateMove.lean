import IU4102JointPrivateSwap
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

variable {P' : V}

theorem JointBanks.incidence (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (mt : rel U k m t) :
    Incident c₀ m ↔ Incident c₀ t := by
  have self := joint.common₁ _ _ _ _ mt mt
  exact ⟨fun ⟨s,sm⟩ => let ⟨x,h,_⟩ := self.mp ⟨_,sm,sm⟩; ⟨x,h⟩,
    fun ⟨s,st⟩ => let ⟨x,h,_⟩ := self.mpr ⟨_,st,st⟩; ⟨x,h⟩⟩

theorem PartTrials.privateMove (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ka : k ∈ a) (ki : succ k i)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (marks : MarkBank w a L W S) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂))
    (tw : t ∈ w) (pt : ¬ Incident c₀ t) (free : ¬ MarkedTarget S U k t)
    (bw : b ∈ w) (dw : d ∈ w) (gh : maps h w w) (gg : maps g w w) :
    ∃ R m, Revision w a L W k S U R ∧ rel R k m t ∧ m ∉ b ∧ Incident c₂ m ∧
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧ (∀ x y, rel R i x y → rel U i x y) ∧
      ∀ Y, DiagramMove w a L W R D₂ Y →
        (∃ y, rel Y k t y ∧ PayloadRequest k d h y) ∧ MarkedUp Y i t S U d g := by
  have hw := trees.nats
  obtain ⟨n,nt⟩ := joint.right.ontoAt ka tw
  obtain ⟨l,lw,bnd⟩ := marks.2
  obtain ⟨B,bw',bb,lb⟩ := jointLength H hw bw lw
  obtain ⟨r,f,rw,gf,lift'⟩ := joint.right.liftPayload H trees ka dw gh
  obtain ⟨s,y,sw,gy,pull⟩ := joint.right.pullBits H hw i dw gg
  obtain ⟨c,cw,rc,sc⟩ := jointLength H hw rw sw
  obtain ⟨u,fu⟩ := pastExists H f c
  obtain ⟨v,yv⟩ := pastExists H y c
  have sub' := (omegaOrd H hw).1 c cw
  obtain ⟨m,x,mw,mb,sib,mc,mx,req,up⟩ := trial n B c u v (joint.right.types nt).2.1 bw' cw
    (pastMaps gf sub' fu) (pastMaps gy sub' yv)
  have pm : ¬ Incident c₀ m := fun ⟨l,lm⟩ =>
    let ⟨r,rm⟩ := mc; away l r m lm rm
  obtain ⟨R,rev,mt,good,same⟩ := joint.privateSwap H trees zz tr ki mid marks.1 nt mw sib.symm
    pm (fun inc => pt ((joint.incidence nt).mp inc))
    (fun sm => mb (lb _ (bnd k m sm))) (fun sn => free ⟨n,sn,nt⟩)
  refine ⟨R,m,rev,mt,fun bad => mb (bb _ bad),mc,good,same,?_⟩
  intro Y move
  obtain ⟨z,tz⟩ := move.target.cellAt ka tw
  have read : PulledBits U i d g c v := by
    intro j t' x' jt td tx
    obtain ⟨js,jx⟩ := pull j t' x' jt td tx
    exact ⟨sc _ js,(valPast yv).mpr ⟨sc _ js,jx⟩⟩
  exact ⟨⟨z,tz,lift' _ _ _ rev.per rev.before (move.cell mt mx tz)
    (req.trim rc (fun _ _ lr => ((valPast fu).trans (and_iff_right (rc _ lr))).symm))⟩,
    read.upper H move up ki mt rev.keep⟩

end IU4102.Native
