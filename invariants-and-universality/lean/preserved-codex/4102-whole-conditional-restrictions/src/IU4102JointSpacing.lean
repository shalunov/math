import IU4102JointOuterFull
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

theorem tripleStepBack (H : ZF V) (hw : omega w) (zz : void z₀)
    (rank : TripleRank w a z₀ i) :
    ∃ x, TripleSucc x i ∧ (void x ∨ lim x ∨ TripleRank w a z₀ x) := by
  obtain ⟨t,b,f,n,ta,lt,base,nw,nz,run,ni⟩ := rank
  rcases natCases H hw n nw with e|⟨m,mw,mn⟩
  · exact (nz (emptyEq H e zz)).elim
  obtain ⟨x,mx⟩ := total run.1 mw
  refine ⟨x,run.2.2 m n x i mn mx ni,?_⟩
  by_cases mz : m = z₀
  · subst m
    cases unique run.1 mx run.2.1
    exact base.imp_right Or.inl
  exact .inr (.inr ⟨t,b,f,m,ta,lt,base,mw,mz,run,mx⟩)

theorem noSuccessiveRungs (H : ZF V) (hw : omega w) (ha : ord a) (zz : void z₀)
    (ia : i ∈ a) (ki : succ k i)
    (one : TripleRank w a z₀ k) (two : TripleRank w a z₀ i) : False := by
  obtain ⟨F,read⟩ := sep H a (fun y => TripleRank w a z₀ y ∧
    ∃ x, succ x y ∧ TripleRank w a z₀ x)
    (both (tripleRankF 1 2 3 0) (ex (both (succF 0 1) (tripleRankF 2 3 4 0))))
    (push w (push a fun _ => z₀))
    (by intro; simp only [andS,exS,succS,tripleRankS,push])
  obtain ⟨y,inF,low⟩ := H.2.1 F (fun bad => bad i ((read i).mpr ⟨ia,two,k,ki,one⟩))
  obtain ⟨ya,ty,x,xy,tx⟩ := (read y).mp inF
  obtain ⟨u,⟨p,q,up,pq,qx⟩,tu⟩ := tripleStepBack H hw zz tx
  obtain ⟨v,⟨r,s,vr,rs,sy⟩,tv⟩ := tripleStepBack H hw zz ty
  cases succUniq H sy xy
  cases succUniq H rs qx
  cases succUniq H vr pq
  have tv' := (tv.resolve_left (fun bad => bad _ (succMem up))).resolve_left
    (fun bad => bad.2 ⟨_,up⟩)
  obtain ⟨b,bu⟩ := triplePredecessor H hw zz tv' up
  have tu' := (tu.resolve_left (fun bad => bad _ (succMem bu))).resolve_left
    (fun bad => bad.2 ⟨_,bu⟩)
  have oy := ordMember ha ya
  have vy := oy.1 _ (succMem xy) _ ((ordMember oy (succMem xy)).1 _ (succMem qx) _ (succMem pq))
  exact low _ vy ((read _).mpr ⟨ha.1 _ ya _ vy,tv',u,up,tu'⟩)

end IU4102.Native
