import IU4102JointStitch
import IU4102NativeMarkedService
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

theorem IndependentChart.patchMaskAtAnyRank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (sx : val u s x) (sy : val v s y) (sd : val p₄ s D₀) (st : val p₅ s D₁)
    (left : Near w I z o N B D₀ Y₀) (right' : Near w I z o N B D₁ Y₁)
    (rq : val p₄ r Y₀) (rr : val p₅ r Y₁) :
    ∃ t, maps t w w ∧ PatchPair w u v B x y r t ∧ val p₄ t Y₀ ∧ val p₅ t Y₁ := by
  have prod := pair'.splice.product
  have gr := (typed pair'.graphs.1 rq).1
  obtain ⟨t,pt⟩ := PatchPair.arbitrary H prod (typed prod.fst sx).2 (typed prod.snd sy).2 gr B
  obtain ⟨l,m,l',m',rl,rm,tl,tm,fl,fm⟩ := pt
  obtain ⟨x',sx',xd⟩ := (pair'.fst _ _).mp sd
  cases unique prod.fst sx sx'
  obtain ⟨A,sa,aD⟩ := (pair'.snd _ _).mp st
  obtain ⟨l'',rl',lp⟩ := (pair'.fst _ _).mp rq
  cases unique prod.fst rl rl'
  obtain ⟨C,rc,cD⟩ := (pair'.snd _ _).mp rr
  obtain ⟨d,td⟩ := total pair'.splice.openMap.fn (typed prod.fst tl).1
  have f := ((pair'.splice.atPair sx sy).mp sa).commuteHeads
    ((pair'.splice.atPair rl rm).mp rc) fl fm ((pair'.splice.atPair tl tm).mp td)
  exact ⟨t,(typed prod.fst tl).1,⟨l,m,l',m',rl,rm,tl,tm,fl,fm⟩,
    (pair'.fst _ _).mpr ⟨l',tl,chart.restore H hw num bank xd lp left fl⟩,
    (pair'.snd _ _).mpr ⟨d,td,chart.restore H hw num bank aD cD right' f⟩⟩

theorem IndependentChart.alignMaskAtAnyRank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : sub k a) (sd : val p₄ s D₀) (st : val p₅ s D₁)
    (yx : Y₀ ∈ X) (zx : Y₁ ∈ X) (pre : RawBelow Y₀ Y₁ k)
    (left : Near w I z o N B D₀ Y₀) (right' : Near w I z o N B D₁ Y₁) :
    ∃ q, maps q w w ∧ Locks u v B s q ∧ val p₄ q Y₀ ∧ val p₅ q Y₁ := by
  have prod := pair'.splice.product
  have gs := (typed pair'.graphs.1 sd).1
  obtain ⟨x,sx⟩ := total prod.fst gs
  obtain ⟨y,sy⟩ := total prod.snd gs
  obtain ⟨r,rr,rt⟩ := (pair'.coverage H hw num bank chart mask ka _ _).mpr
    ⟨yx,zx,pre⟩
  obtain ⟨t,gt,fix,ty,tz⟩ := pair'.patchMaskAtAnyRank H hw num bank chart sx sy sd st left right' rr rt
  exact ⟨t,gt,fix.keepMask prod sx sy,ty,tz⟩

theorem IndependentChart.restoreAtAnyRank (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (dw : d ∈ w)
    (sx : val u s x) (sy : val v s y)
    (sd : val p₄ s D₀) (st : val p₅ s D₁)
    (left : Near w I z o N d D₀ Y₀) (right' : Near w I z o N d D₁ Y₁)
    (rq : val p₄ r Y₀) (rr : val p₅ r Y₁) :
    ∃ t, maps t w w ∧ SameWord s t d ∧ PatchPair w u v d x y r t ∧
      val p₄ t Y₀ ∧ val p₅ t Y₁ := by
  obtain ⟨t,gt,patch,ty,tz⟩ := pair'.patchMaskAtAnyRank H hw num bank chart sx sy sd st left right' rq rr
  obtain ⟨l,m,l',m',rl,rm,tl,tm,fl,fm⟩ := patch
  exact ⟨t,gt,(pair'.splice.product.prefixEq _ _ _ _ _ _ _ sx sy tl tm dw).mpr ⟨fl.head,fm.head⟩,
    ⟨l,m,l',m',rl,rm,tl,tm,fl,fm⟩,ty,tz⟩
#print axioms IndependentChart.restoreAtAnyRank
#print axioms IndependentChart.alignMaskAtAnyRank
end IU4102.Native
