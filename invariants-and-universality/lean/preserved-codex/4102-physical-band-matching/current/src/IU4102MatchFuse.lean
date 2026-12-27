import IU4102MatchDense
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


theorem PackedSide.lift (prod : StreamProduct w u v) (raw : RawAddressData w a D)
    (target : RawAddressData w a Y)
    (pack : PackedSide w a L W N u v D Y b)
    (cx : val u c x) (cy : val v c y) (dw : d ∈ w) (bc : SameWord b c d)
    (near : Near w I z o N d Y Z) :
    ∃ U R p q Y', DiagramMove w a L W U D Y' ∧ Mirrors U R ∧
      Tape w N U p ∧ Tape w N R q ∧ SameWord p x d ∧ SameWord q y d ∧ Near w I z o N d Y' Z := by
  obtain ⟨U,act,⟨R,p,q,bp,bq,mir,ax,ay⟩,mv⟩ := pack
  obtain ⟨px,qy⟩ := (prod.prefixEq _ _ _ _ _ _ _ bp bq cx cy dw).mp bc
  exact ⟨U,R,p,q,Y,⟨act,raw,target,mv⟩,mir,ax,ay,px,qy,near⟩

set_option maxHeartbeats 1200000 in
theorem CodedWindow.close (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (pull : ∀ n r, n ∈ w → maps r w w → (row A n r ↔ ∃ s, val u r s ∧ row D n s))
    (gr : maps r w w) (pass : Passes w A r)
    (limit : ∀ d, d ∈ w → ∃ y, y ∈ P ∧ SameWord y r d) :
    MeetsByIndex w a L W p₄ p₅ D D₀ D₁ := by
  have prod := pair'.splice.product
  obtain ⟨s,rs⟩ := total prod.fst gr
  obtain ⟨t,rt⟩ := total prod.snd gr
  have gs := (typed prod.fst rs).2
  have gt := (typed prod.snd rt).2
  obtain ⟨b,tb⟩ := total prod.fst gt
  obtain ⟨c,tc⟩ := total prod.snd gt
  obtain ⟨x₀,bx⟩ := total prod.fst (typed prod.fst tb).2
  obtain ⟨y₀,by'⟩ := total prod.snd (typed prod.fst tb).2
  obtain ⟨x₁,cx⟩ := total prod.fst (typed prod.snd tc).2
  obtain ⟨y₁,cy⟩ := total prod.snd (typed prod.snd tc).2
  obtain ⟨Z₀,sz₀⟩ := total pair'.graphs.1 gs
  obtain ⟨Z₁,sz₁⟩ := total pair'.graphs.2 gs
  have left := (typed pair'.graphs.1 sz₀).2
  have right' := (typed pair'.graphs.2 sz₁).2
  have clusters : OrbitCluster w a L W I z o N D₀ Z₀ x₀ y₀ ∧ OrbitCluster w a L W I z o N D₁ Z₁ x₁ y₁ := by
    unfold OrbitCluster
    rw [← forall_and]
    intro d
    rw [← forall_and]
    intro dw
    obtain ⟨r',in',word⟩ := limit d dw
    obtain ⟨s',t',b',c',Y₀,Y₁,rs',rt',tb',tc',sy₀,sy₁,pack₀,pack₁⟩ := ((spec _).mp in').1.2
    obtain ⟨ss,tt⟩ := (prod.prefixEq _ _ _ _ _ _ _ rs' rt' rs rt dw).mp word
    obtain ⟨bb,cc⟩ := (prod.prefixEq _ _ _ _ _ _ _ tb' tc' tb tc dw).mp tt
    obtain ⟨near₀,near₁⟩ := pair'.nearPair H trees.nats num bank chart sy₀ sy₁ sz₀ sz₁ dw ss
    exact ⟨pack₀.lift prod raw₀ ((chart.space _).mp (typed pair'.graphs.1 sy₀).2) bx by' dw bb near₀,
      pack₁.lift prod raw₁ ((chart.space _).mp (typed pair'.graphs.2 sy₁).2) cx cy dw cc near₁⟩
  refine ⟨s,Z₀,Z₁,gs,?_,sz₀,sz₁,clusters.1.reindex H trees num bank chart raw₀ left
    (typed prod.fst bx).2 (typed prod.snd by').2,clusters.2.reindex H trees num bank chart raw₁ right'
    (typed prod.fst cx).2 (typed prod.snd cy).2⟩
  intro n nw
  obtain ⟨s',rs',hit⟩ := (pull _ _ nw gr).mp (pass _ nw)
  exact unique prod.fst rs' rs ▸ hit

theorem OuterExtension.fuse (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (ad : AD w) (ka : k ∈ a)
    (start : StartsWith w a L W I z o N k p₄ p₅ D₀ D₁ (fun _ Y₀ Y₁ => RawBelow Y₀ Y₁ k))
    (ext' : OuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁) :
    MeetsByIndex w a L W p₄ p₅ D D₀ D₁ := by
  obtain ⟨P,spec⟩ := codedWindow H w a L W N u v k p₄ p₅ D₀ D₁
  obtain ⟨A,pull⟩ := pullComponents H w u D
  have prod := pair'.splice.product
  have dense := spec.dense H trees num bank chart prod pair'.graphs ka raw₀ raw₁ pull ext'
  obtain ⟨d,dw,_⟩ := trees.nats.1.1
  obtain ⟨_,_,_,_,_,_,_,_,win,gs,_⟩ := start d dw
  obtain ⟨x,_,_,_,xp,_⟩ := spec.pack num bank H prod win gs
  obtain ⟨r,gr,pass,limit⟩ := dense.branch H trees.nats ad (fun _ y => ((spec _).mp y).1.1) ⟨x,xp⟩
  exact spec.close H trees num bank chart pair' raw₀ raw₁ pull gr pass limit


end IU4102.Native
