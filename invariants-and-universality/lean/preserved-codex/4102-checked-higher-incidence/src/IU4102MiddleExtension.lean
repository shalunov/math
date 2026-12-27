import IU4102PullIncident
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



/-- For a fixed class on the displayed wing, a fresh member with all
private bits prescribed. The other projection and a reciprocal
endpoint member are fresh too. Class bits on the displayed wing stay fixed. -/
def MiddleExtension (w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D : V) : Prop :=
  ∀ s b d h g, s ∈ w → b ∈ w → d ∈ w → maps h d w → maps g d w →
  ∃ m l n, m ∈ w ∧ l ∈ w ∧ n ∈ w ∧ m ∉ b ∧ l ∉ b ∧ n ∉ b ∧
    Siblings w a L W i s m ∧ val p₀ m s ∧ val p₁ m l ∧ MemberPair p₃ p₁ q₃ q₁ n m ∧
    (∀ r v, r ∈ d → val h r v → ¬ Incident c₀ r → (LinkBit D i m r ↔ void v)) ∧
    (j ∈ a → ReadsUp D j m d g) ∧
    ∀ m' r, val p₀ m' s → Incident c₀ r → (LinkBit D i m r ↔ LinkBit D i m' r)

theorem GridTrials.extendClass (H : ZF V) (hw : omega w)
    (proj : ClassLabels w a L W i p₀ True)
    (ep : PairSide w a L W k i j c₄ p₃ q₃ e₃ priv₁ local₁)
    (mid : PairSide w a L W k i j c₁ p₁ q₁ e₁ True local₃)
    (fi : FibreInjection w a L W i f) (section' : ∀ t m r, val f t m → val q₃ t r → val p₃ m r)
    (trials : FibreTrials w a L W i j f D₁) (grid : GridTrials w a L W i j p₀ p₁ Z)
    (class' : ClassBits D₂ i c₀ p₀) (cross : CrossBits D₁ D₂ i c₄ c₁ p₃ p₁ q₃ q₁)
    (other : ∀ m r, m ∈ w → r ∈ w → ¬ Incident c₀ r → ¬ Incident c₁ r →
      (LinkBit D₂ i m r ↔ LinkBit Z i m r))
    (above : ∀ m r, LinkBit D₂ j m r ↔ LinkBit Z j m r) :
    MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂ := by
  intro s b d h g sw bw dw gh gg
  obtain ⟨e,t,ew,gt,pull⟩ := ep.common.pullDemand H hw mid.common dw gh
  obtain ⟨n,u,l,nw,nb,sn,un,ul,lb,down,_⟩ := trials.fresh H hw fi mid.sharedClasses sw bw ew gt gt
  obtain ⟨r,ur⟩ := total ep.sharedClasses.labels (typed fi.1 un).1
  have nr := section' u n r un ur
  have lw := (typed mid.sharedClasses.labels ul).2
  have sl := sn.trans ((ep.classes.parent n r nr).trans
    ((ep.sharedClasses.parent u r ur).symm.trans (mid.sharedClasses.parent u l ul)))
  obtain ⟨m,mw,mb,ms,ml,free,up⟩ := grid s l b d h g sw lw sl bw dw gh gg
  have pair' : MemberPair p₃ p₁ q₃ q₁ n m := ⟨r,l,nr,ml,u,ur,ul⟩
  refine ⟨m,l,n,mw,lw,nw,mb,lb,nb,(proj.parent m s ms).symm,ms,ml,pair',?_,?_,?_⟩
  · intro a' v ad' av private'
    by_cases old : Incident c₁ a'
    · obtain ⟨r',re,sh,rv⟩ := pull a' v ad' av old
      exact (cross n m r' a' pair' sh).symm.trans (down r' v re rv)
    exact (other m a' mw ((omegaOrd H hw).1 d dw a' ad') private' old).trans (free a' v ad' av)
  · intro ja r' v rd rv
    exact (above r' m).trans (up ja r' v rd rv)
  rintro m' a' ms' ⟨u',ua⟩
  exact class' m m' a' ⟨s,ms,ms'⟩ ⟨u',ua,ua⟩

theorem MiddleExtension.kept
    (ext' : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (li : ∀ m r, LinkBit D₂ i m r ↔ LinkBit Y i m r)
    (lj : ∀ m r, LinkBit D₂ j m r ↔ LinkBit Y j m r) :
    MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ Y := by
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,l,n,mw,lw,nw,mb,lb,nb,sib,ms,ml,pair',free,up,same⟩ := ext' s b d h g sw bw dw gh gg
  exact ⟨m,l,n,mw,lw,nw,mb,lb,nb,sib,ms,ml,pair',
    fun r v rd rv pr => (li m r).symm.trans (free r v rd rv pr),
    fun ja r v rd rv => (lj r m).symm.trans (up ja r v rd rv),
    fun m' r ms' ir => (li m r).symm.trans ((same m' r ms' ir).trans (li m' r))⟩

end IU4102.Native
