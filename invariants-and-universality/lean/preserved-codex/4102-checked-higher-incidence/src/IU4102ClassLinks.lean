import IU4102ClassRepresentatives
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



theorem CopiesAt.elsewhere (ch : CopiesAt w a D i c p r Y) (li : l ≠ i) (m n : V) :
    LinkBit D l m n ↔ LinkBit Y l m n :=
  ⟨fun ⟨v,⟨f,lf,mv⟩,nv⟩ => ⟨v,⟨f,(ch.2.1 l li f).mp lf,mv⟩,nv⟩,
   fun ⟨v,⟨f,lf,mv⟩,nv⟩ => ⟨v,⟨f,(ch.2.1 l li f).mpr lf,mv⟩,nv⟩⟩

theorem CopiesAt.privateBit (ch : CopiesAt w a D i c p r Y)
    (mw : m ∈ w) (nw : n ∈ w) (free : ¬ Incident c n) :
    LinkBit D i m n ↔ LinkBit Y i m n :=
  ⟨fun bit => (ch.2.2 m n mw nw).mpr (.inr ⟨free,bit⟩),
    fun bit => (((ch.2.2 m n mw nw).mp bit).resolve_left (fun h' => free h'.1)).2⟩

theorem CopiesAt.representative (ch : CopiesAt w a D i c p r Y)
    (classes : ClassLabels w a L W i p priv₀)
    (rep : Representatives w a L W i p r) (bm : val r b m) (nw : n ∈ w) :
    LinkBit D i m n ↔ LinkBit Y i m n := by
  have mw := (typed rep.1.1 bm).2
  have mb := rep.2 b m bm
  by_cases inc : Incident c n
  · refine Iff.symm ((ch.2.2 m n mw nw).trans ⟨?_,fun h' => .inl ⟨inc,b,m,mb,bm,h'⟩⟩)
    rintro (⟨_,b',l,mb',bl,hit⟩|⟨no,_⟩)
    · cases unique classes.labels mb mb'
      cases unique rep.1.1 bm bl
      exact hit
    exact (no inc).elim
  exact ch.privateBit mw nw inc

theorem CopiesAt.classes (ch : CopiesAt w a D i c p r Y)
    (cl : ClassLabels w a L W i p priv₀)
    (gc : maps c w w) : ClassBits Y i c p := by
  rintro m n l ⟨b,mb,nb⟩ ⟨t,tl,_⟩
  have lw := (typed gc tl).2
  have inc : Incident c l := ⟨t,tl⟩
  have bit (u : V) (ub : val p u b) : LinkBit Y i u l ↔ ∃ v, val r b v ∧ LinkBit D i v l := by
    refine (ch.2.2 u l (typed cl.labels ub).1 lw).trans ?_
    constructor
    · rintro (⟨_,b',v,ub',bv,hit⟩|⟨no,_⟩)
      · cases unique cl.labels ub ub'
        exact ⟨v,bv,hit⟩
      exact (no inc).elim
    rintro ⟨v,bv,hit⟩
    exact .inl ⟨inc,b,v,ub,bv,hit⟩
  exact (bit m mb).trans (bit n nb).symm

theorem CopiesAt.extra (ch : CopiesAt w a D j f e r Y)
    (side : PairSide w a L W k i j c p q e priv₀ local₀)
    (rp : Representatives w a L W i p h)
    (gf : FibreInjection w a L W i f)
    (desc : ∀ t m, val f t m ↔ ∃ b, val q t b ∧ val h b m) :
    ExtraBits Y j p q e := by
  intro m n l group' pair'
  by_cases act : ¬ priv₀ ∧ local₀
  · obtain ⟨b,_,lb,_,t,tb,_⟩ := pair'
    obtain ⟨v,bv⟩ := total rp.1.1 (typed side.classes.labels lb).2
    cases side.classes.unique act.1 l v b lb (rp.2 b v bv)
    have tl := (desc t l).mpr ⟨b,tb,bv⟩
    exact ch.classes side.extra gf.1 m n l group' ⟨t,tl,tl⟩
  obtain ⟨b,mb,nb⟩ := group'
  rw [side.extra.unique act m n b mb nb]

theorem CopiesAt.trials (H : ZF V) (hw : omega w)
    (ch : CopiesAt w a D i c p r Y) (ij : succ i j)
    (side : PairSide w a L W k i j c p q e priv₀ local₀)
    (rep : Representatives w a L W i p r)
    (gf : FibreInjection w a L W i f)
    (desc : ∀ t m, val f t m ↔ ∃ b, val q t b ∧ val r b m)
    (tr : FibreTrials w a L W i j f D) : RichSide w a L W i j p q Y := by
  refine ⟨f,gf,?_,?_⟩
  · intro t m b tm tb
    obtain ⟨b',tb',bm⟩ := (desc t m).mp tm
    cases unique side.sharedClasses.labels tb tb'
    exact rep.2 b m bm
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,t,mw,mb,sib,tm,down,up⟩ := tr s b d h g sw bw dw gh gg
  obtain ⟨u,_,um⟩ := (desc t m).mp tm
  have ji : j ≠ i := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  exact ⟨m,t,mw,mb,sib,tm,fun n v nd nv =>
    (ch.representative side.classes rep um ((omegaOrd H hw).1 d dw n nd)).symm.trans (down n v nd nv),
    fun ja n v nd nv => (ch.elsewhere ji n m).symm.trans (up ja n v nd nv)⟩

end IU4102.Native
