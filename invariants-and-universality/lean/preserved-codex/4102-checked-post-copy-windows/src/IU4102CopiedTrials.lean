import IU4102OuterRequests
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



theorem CopiesAt.injectiveRow (ch : CopiesAt w a D i c p r Y)
    (cl : ClassLabels w a L W i p priv₀) (one : ¬ priv₀)
    (rep : Representatives w a L W i p r) (mw : m ∈ w) (nw : n ∈ w) :
    LinkBit D i m n ↔ LinkBit Y i m n := by
  obtain ⟨b,mb⟩ := total cl.labels mw
  obtain ⟨l,bl⟩ := total rep.1.1 (typed cl.labels mb).2
  cases cl.unique one m l b mb (rep.2 b l bl)
  exact ch.representative cl rep bl nw

theorem PreparedSide.localFree (H : ZF V) (hw : omega w)
    (ij : succ i j) (side : PairSide w a L W k i j c p q e priv₀ local₀)
    (prep : PreparedSide w a L W k i j l c p q e D U Y)
    (one : ¬ priv₀) (trials : FreeMembers w a L W i j D p q) :
    FreeMembers w a L W i j Y p q := by
  obtain ⟨r,t,f,rp,_,desc,cu,cy⟩ := prep.copies
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,mw,mb,sib,⟨v,mv,local'⟩,down,up⟩ := trials s b d h g sw bw dw gh gg
  have private' : ¬ Incident f m := by
    rintro ⟨u,um⟩
    obtain ⟨w',uw,wm⟩ := (desc u m).mp um
    cases unique side.classes.labels mv (rp.2 w' m wm)
    exact local' ⟨u,uw⟩
  have ji : j ≠ i := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  refine ⟨m,mw,mb,sib,⟨v,mv,local'⟩,?_,?_⟩
  · intro n x nd nx
    have lo := cu.injectiveRow side.classes one rp mw ((omegaOrd H hw).1 d dw n nd)
    exact (prep.lower m n).symm.trans (lo.symm.trans (down n x nd nx))
  intro ja n x nd nx
  have hi := cy.privateBit ((omegaOrd H hw).1 d dw n nd) mw private'
  exact hi.symm.trans ((cu.elsewhere ji n m).symm.trans (up ja n x nd nx))

theorem PreparedSide.firstTrials (H : ZF V) (hw : omega w)
    (ij : succ i j) (side : PairSide w a L W k i j c p q e priv₀ local₀)
    (prep : PreparedSide w a L W k i j l c p q e D U Y)
    (loc : local₀ → FreeMembers w a L W i j D p q) :
    OuterTrials w a L W i j Y p := by
  intro s b d h g sw bw dw gh gg
  by_cases acts : ¬ priv₀ ∧ local₀
  · obtain ⟨v,vw,bd⟩ := reverseBound H hw side.classes.labels (side.classes.unique acts.1) bw
    obtain ⟨u,uw,vu,bu⟩ := jointLength H hw vw bw
    obtain ⟨m,mw,mu,sm,⟨r,mr,_⟩,down,up⟩ :=
      prep.localFree H hw ij side acts.1 (loc acts.2) s u d h g sw uw dw gh gg
    exact ⟨m,r,mw,fun mb => mu (bu m mb),sm,mr,fun rb => mu (vu m (bd m r mr rb)),down,up⟩
  obtain ⟨_,t,_,_,tp,_,_,cy⟩ := prep.copies
  obtain ⟨f,fi,proj,tr⟩ := prep.trials
  obtain ⟨m,u,r,mw,mb,sm,um,ur,rb,down,up⟩ :=
    tr.fresh H hw fi side.sharedClasses sw bw dw gh gg
  refine ⟨m,r,mw,mb,sm,proj u m r um ur,rb,
    fun n x nd nx => (prep.lower m n).symm.trans (down n x nd nx),?_⟩
  intro ja n x nd nx
  have keep := cy.injectiveRow side.extra acts tp ((omegaOrd H hw).1 d dw n nd) mw
  exact keep.symm.trans (up ja n x nd nx)

theorem PreparedSide.extraTrials (H : ZF V) (hw : omega w)
    (prep : PreparedSide w a L W k i j l c p q e D U Y) (ja : j ∈ a) :
    OuterTrials w a L W j l Y e := by
  obtain ⟨t,tp,tr⟩ := prep.upper
  intro s b d h g sw bw dw gh gg
  obtain ⟨v,vw,bd⟩ := forwardBound H hw tp.1.1 bw
  obtain ⟨u,uw,vu,bu⟩ := jointLength H hw vw bw
  obtain ⟨m,r,mw,mu,sm,rm,down,up⟩ := tr ja s u d h g sw uw dw gh gg
  exact ⟨m,r,mw,fun mb => mu (bu m mb),sm,tp.2 r m rm,fun rb => mu (vu m (bd r m rb rm)),down,up⟩

end IU4102.Native
