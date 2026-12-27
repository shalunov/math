import IU4102LockSections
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



def KeepPayloads (k b X Y : V) : Prop :=
  ∀ m x, m ∈ b → rel X k m x → rel Y k m x

theorem PhysicalChart.keepStrip (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (zk : void k) (bw : b ∈ w) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (xd : val p x D) (yt : val p y T) (same : SameWord x y M) :
    KeepPayloads k b D T := by
  intro m v mb mv
  have raw := (chart.space _).mp (typed chart.fn yt).2
  have mw := (omegaOrd H hw).1 b bw m mb
  obtain ⟨r,mr⟩ := raw.cellAt ka mw
  obtain ⟨c,mc⟩ := bank.slot ka mw
  obtain ⟨h,gh,read⟩ := trialStream H hw num (typed chart.fn xd).1 (bank.typeOf mc).2.2
  have src := (read _).mpr rfl
  have dst : TrialStream w I z o y c h := by
    refine ⟨gh,?_⟩
    intro n t
    rw [src.2]
    apply and_congr_right
    intro nw
    obtain ⟨j,pos⟩ := bank.position H hw num ka mw nw
    exact (pos.digit H hw num bank mc x t).trans ((same _ t ((mask _).mpr ⟨m,n,mb,pos⟩)).trans
      (pos.digit H hw num bank mc y t).symm)
  have eq := TrialCell.zeroRank H src dst ((chart.cell bank xd mc).mp mv)
    ((chart.cell bank yt mc).mp mr) zk
  exact eq.symm ▸ mr

theorem IndependentChart.keepStrip (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a) (zk : void k)
    (bw : b ∈ w) (strip : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (locks : Locks u v M q t) (q₀ : val p₄ q D₀) (q₁ : val p₅ q D₁)
    (t₀ : val p₄ t Y₀) (t₁ : val p₅ t Y₁) :
    KeepPayloads k b D₀ Y₀ ∧ KeepPayloads k b D₁ Y₁ := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  obtain ⟨x,qx,xd⟩ := (pair'.fst _ _).mp q₀
  obtain ⟨y,qy⟩ := total prod.snd (typed prod.fst qx).1
  obtain ⟨x',tx,xt⟩ := (pair'.fst _ _).mp t₀
  obtain ⟨y',ty'⟩ := total prod.snd (typed prod.fst tx).1
  obtain ⟨sx,sy⟩ := locks _ _ _ _ qx qy tx ty'
  exact ⟨chart.keepStrip H trees.nats num bank ka zk bw strip xd xt sx,
    chart.keepStrip H trees.nats num bank ka zk bw strip
      ((pair'.emptySplice H mask zk qx qy _).mp q₁)
      ((pair'.emptySplice H mask zk tx ty' _).mp t₁) sy⟩

theorem PhysicalChart.moveBelow (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ia : i ∈ a)
    (mv : DiagramMove w a L W U D Y) (pre : RawBelow A D i)
    (xp : val p x A) (yp : val p y T) (motion : CodeMotion w I z o N L W U x y) :
    RawBelow T Y i :=
  (motion.diagram H num bank trees mv.per chart xp yp).below H trees mv ia
    (fun _ _ _ _ => Iff.rfl) pre


end IU4102.Native
