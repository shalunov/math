import IU4102MotionSound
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


theorem FixedDiagram.goodCompletions (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ka : k ∈ a)
    (xd : val p x D₀) (yt : val p y D₁)
    (fx : FreeColumns w I z o x) (fy : FreeColumns w I z o y)
    (sec₀ : GoodSection w S D x) (sec₁ : GoodSection w S D y)
    (same : meet R k D₀ D₁) :
    ∃ l r b d T₀ T₁, FixedHead w x S l b ∧ FixedHead w y S r d ∧
      Passes w D b ∧ Passes w D d ∧ val p b T₀ ∧ val p d T₁ ∧
      Reindexed w a L W T₀ T₁ ∧ meet R a T₀ T₁ := by
  obtain ⟨gx,dx⟩ := typed chart.fn xd
  obtain ⟨gy,tx⟩ := typed chart.fn yt
  obtain ⟨J₀,dj⟩ := total data.family dx
  obtain ⟨J₁,tj⟩ := total data.family tx
  have pre₀ := chart.simple H data hw ha lad tw num bank xd fx dj
  have pre₁ := chart.simple H data hw ha lad tw num bank yt fy tj
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  have sub' : sub k a := ha.1 k ka
  obtain ⟨U,h,per,perm,_,read,carry⟩ := data.borelTails H hw ha lad tw ad obs zz tr ka dj tj
    (fun i ik => pre₀ i (sub' i ik)) (fun i ik => pre₁ i (sub' i ik)) same
  obtain ⟨g,lift'⟩ := liftGraph H num bank per trees
  obtain ⟨S₀,gs₀,pass₀⟩ := sec₀
  obtain ⟨S₁,gs₁,pass₁⟩ := sec₁
  obtain ⟨l,r,lr,ok₀,ok₁⟩ := openTransport H hw ad (lift'.isOpen H num bank per trees) gs₀ gs₁
  obtain ⟨gl,gr⟩ := typed lift'.fn lr
  obtain ⟨b,gb,eb⟩ := fixedHead H gx S gl
  obtain ⟨d,gd,ed⟩ := fixedHead H gy S gr
  have head₀ := (eb b).mpr rfl
  have head₁ := (ed d).mpr rfl
  obtain ⟨T₀,v₀⟩ := total chart.fn gb
  obtain ⟨T₁,v₁⟩ := total chart.fn gd
  obtain ⟨Y₀,l₀⟩ := total chart.fn gl
  obtain ⟨Y₁,r₁⟩ := total chart.fn gr
  obtain ⟨old₀,tail₀⟩ := chart.splice H hw num bank mask sub' xd l₀ v₀ head₀
  obtain ⟨old₁,tail₁⟩ := chart.splice H hw num bank mask sub' yt r₁ v₁ head₁
  obtain ⟨T,hT⟩ := total perm.onX (typed chart.fn v₀).2
  have move : DiagramMove w a L W U T₀ T :=
    ⟨per,(data.raw _).mp (typed chart.fn v₀).2,(data.raw _).mp (typed perm.onX hT).2,
      ((read T₀ T).mp hT).2⟩
  obtain ⟨top,pre⟩ := carry T₀ T hT
  have eq := ((lift'.read l r).mp lr).2.completed H num bank per trees chart gl l₀ r₁
    tail₀ tail₁ move ((data.raw T₁).mp (typed chart.fn v₁).2)
    ((pre.mp old₀).symm.trans old₁)
  subst T
  exact ⟨l,r,b,d,T₀,T₁,head₀,head₁,pass₀ l b gl ok₀ head₀,pass₁ r d gr ok₁ head₁,
    v₀,v₁,⟨U,move⟩,top⟩


end IU4102.Native
