import IU4102JointTieDomain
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

theorem TieDomain.closed (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k)
    (prod : StreamProduct w u v) (domain : TieDomain w I z o k h f V₀ V₁ u v P) (gh : maps h w w) (gf : maps f w w) :
    ClosedCodes w P := by
  refine ⟨fun _ h => ((domain _).mp h).1,?_⟩
  intro r gr approx
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  obtain ⟨D,yd⟩ := total full.graphs.1 (typed prod.snd ry).2
  obtain ⟨T,yt⟩ := total full.graphs.2 (typed prod.snd ry).2
  have hit : ∀ d, d ∈ w → ∃ x' Y Z, SameWord x' x d ∧
      RawAddressData w a Y ∧ RawAddressData w a Z ∧
      SeenBase w I z o k h Y x' ∧ SeenBase w I z o k f Z x' ∧
      Near w I z o N d Y D ∧ Near w I z o N d Z T := by
    intro d dw
    obtain ⟨s,sp,sr⟩ := approx d dw
    obtain ⟨x',sx⟩ := total prod.fst ((domain _).mp sp).1
    obtain ⟨y',sy⟩ := total prod.snd ((domain _).mp sp).1
    obtain ⟨Y,sY⟩ := total full.graphs.1 (typed prod.snd sy).2
    obtain ⟨Z,sZ⟩ := total full.graphs.2 (typed prod.snd sy).2
    obtain ⟨a₀,a₁⟩ := domain.read prod full.graphs sp sx sy sY sZ
    obtain ⟨xx,yy⟩ := (prod.prefixEq _ _ _ _ _ _ _ sx sy rx ry dw).mp sr
    exact ⟨x',Y,Z,xx,(chart.space _).mp (typed full.graphs.1 sY).2,
      (chart.space _).mp (typed full.graphs.2 sZ).2,a₀.seen H hw num gh,a₁.seen H hw num gf,
      full.keep _ _ _ _ _ _ _ sY sZ yd yt dw yy⟩
  have read : ∀ m b n l, m ∈ w → n ∈ w → FirstNumber w I z o b n l →
      (∀ v, val h m b → rel D k m v → (ColumnZero k v n ↔ VacantDigit x l)) ∧
      (∀ v, val f m b → rel T k m v → (ColumnZero k v n ↔ VacantDigit x l)) := by
    intro m b n l mw nw key
    obtain ⟨p',pos⟩ := bank.position H hw num ka mw nw
    obtain ⟨e',ew,pe⟩ := hw.1.2 _ (pos.extent bank).1
    obtain ⟨b',bw,lb⟩ := hw.1.2 _ key.1
    obtain ⟨d,dw,ed,bd⟩ := jointLength H hw ew bw
    obtain ⟨x',Y,Z,xx,rY,rZ,hs,fs,ny,nz⟩ := hit d dw
    have eq : VacantDigit x' l ↔ VacantDigit x l := by
      simp only [VacantDigit,xx l _ (bd _ (succMem lb))]
    constructor
    · intro v mb mv
      obtain ⟨t,mt⟩ := rY.cellAt ka mw
      exact (ny _ _ _ _ _ _ (ed _ (succMem pe)) pos mt mv).1.symm.trans
        ((hs _ _ _ _ _ mb mt nw key).trans eq)
    intro v mb mv
    obtain ⟨t,mt⟩ := rZ.cellAt ka mw
    exact (nz _ _ _ _ _ _ (ed _ (succMem pe)) pos mt mv).1.symm.trans
      ((fs _ _ _ _ _ mb mt nw key).trans eq)
  refine (domain _).mpr ⟨gr,x,y,D,T,rx,ry,yd,yt,?_,?_⟩
  · apply SeenBase.read H hw num chart ka zk gh (typed full.graphs.1 yd).2 (typed prod.fst rx).2
    exact fun _ _ _ _ _ mb mv nw key => (read _ _ _ _ (typed gh mb).1 nw key).1 _ mb mv
  apply SeenBase.read H hw num chart ka zk gf (typed full.graphs.2 yt).2 (typed prod.fst rx).2
  exact fun _ _ _ _ _ mb mv nw key => (read _ _ _ _ (typed gf mb).1 nw key).2 _ mb mv

end IU4102.Native
