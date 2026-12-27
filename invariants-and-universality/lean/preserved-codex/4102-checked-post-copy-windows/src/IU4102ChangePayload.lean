import IU4102LiftPayload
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



def CanChangePayload (w a L W k i D S U : V) : Prop :=
  ∀ t b d h g, t ∈ w → ¬ MarkedTarget S U k t → b ∈ w → d ∈ w → maps h w w → maps g w w →
    ∃ U' m, Revision w a L W k S U U' ∧ rel U' k m t ∧ m ∉ b ∧
      ∀ Y, DiagramMove w a L W U' D Y →
        (∃ y, rel Y k t y ∧ PayloadRequest k d h y) ∧ MarkedUp Y i t S U d g

theorem OuterPayload.change (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i)
    (old : TreeAction w a L W U) (marks : MarkBank w a L W S)
    (trial : OuterPayload w a L W k i D) : CanChangePayload w a L W k i D S U := by
  intro t b d h g tw free bw dw gh gg
  have hw := trees.nats
  obtain ⟨n,nt⟩ := old.ontoAt ka tw
  obtain ⟨l,lw,bnd⟩ := marks.2
  obtain ⟨B,bw',bb,lb⟩ := jointLength H hw bw lw
  obtain ⟨r,f,rw,gf,lift'⟩ := old.liftPayload H trees ka dw gh
  obtain ⟨s,y,sw,gy,pull⟩ := old.pullBits H hw i dw gg
  obtain ⟨c,cw,rc,sc⟩ := jointLength H hw rw sw
  obtain ⟨u,fu⟩ := pastExists H f c
  obtain ⟨v,yv⟩ := pastExists H y c
  have sub' := (omegaOrd H hw).1 c cw
  obtain ⟨m,x,mw,mb,sib,_,mx,req,up⟩ := trial n B c u v (old.types nt).2.1 bw' cw
    (pastMaps gf sub' fu) (pastMaps gy sub' yv)
  obtain ⟨U',act,mt,keep,before⟩ := old.reassign H trees marks.1 nt mw sib.symm
    (fun sm => mb (lb _ (bnd k m sm))) (fun sn => free ⟨n,sn,nt⟩)
  refine ⟨U',m,⟨act,keep,before⟩,mt,fun bad => mb (bb _ bad),?_⟩
  intro Y move
  obtain ⟨z,tz⟩ := move.target.cellAt ka tw
  have read : PulledBits U i d g c v := by
    intro j t' x' jt td tx
    obtain ⟨js,jx⟩ := pull j t' x' jt td tx
    exact ⟨sc _ js,(valPast yv).mpr ⟨sc _ js,jx⟩⟩
  exact ⟨⟨z,tz,lift' _ _ _ act before (move.cell mt mx tz)
    (req.trim rc (fun _ _ lr => ((valPast fu).trans (and_iff_right (rc _ lr))).symm))⟩,
    read.upper H move up ki mt keep⟩

def CanChange (w a L W k i j l p e D S U : V) : Prop :=
  CanChangePayload w a L W k i D S U ∧ CanChangeRow w a L W i j D p S U ∧
  (j ∈ a → CanChangeRow w a L W j l D e S U)

theorem PostCopy.change (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (old : TreeAction w a L W U) (marks : MarkBank w a L W S)
    (trials : PostCopy w a L W k i j l p e D) : CanChange w a L W k i j l p e D S U :=
  ⟨trials.first.change H trees (trees.height.1 i ia _ (succMem ki)) ki old marks,
   trials.next.change H trees ki ij ia old marks,
   fun ja => (trials.last ja).change H trees ij jl ja old marks⟩

end IU4102.Native
