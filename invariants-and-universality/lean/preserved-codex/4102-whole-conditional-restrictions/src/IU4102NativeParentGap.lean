import IU4102MatchBottom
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


theorem TripleRank.preStep (H : ZF V) (hw : omega w) (zz : void z)
    (hy : TripleRank w a z y) :
    ∃ x, TripleSucc x y ∧ ((void x ∨ lim x) ∨ TripleRank w a z x) := by
  obtain ⟨t,b,f,n,ta,lt,base,nw,nz,run,ny⟩ := hy
  rcases natCases H hw n nw with zn|⟨m,mw,mn⟩
  · exact (nz (emptyEq H zn zz)).elim
  obtain ⟨x,mx⟩ := total run.1 mw
  refine ⟨x,run.2.2 m n x y mn mx ny,?_⟩
  by_cases eq : m = z
  · subst m
    exact .inl (unique run.1 run.2.1 mx ▸ base)
  exact .inr ⟨t,b,f,m,ta,lt,base,mw,eq,run,mx⟩

def OneTwo (x y : V) : Prop := succ x y ∨ ∃ t, succ x t ∧ succ t y

def oneTwoF (x y : Nat) : F := alt (succF x y) (ex (both (succF (x+1) 0) (succF 0 (y+1))))

theorem oneTwoS (s : Nat → V) (x y : Nat) :
    sat (oneTwoF x y) s ↔ OneTwo (s x) (s y) := by
  simp only [oneTwoF,OneTwo,orS,exS,andS,succS,push]

theorem TripleSucc.shiftOneTwo (H : ZF V) (hp : TripleSucc p x) (hq : TripleSucc q y)
    (near : OneTwo x y) : OneTwo p q := by
  obtain ⟨p₀,p₁,h₀,h₁,h₂⟩ := hp
  obtain ⟨q₀,q₁,g₀,g₁,g₂⟩ := hq
  rcases near with xy|⟨t,xt,ty⟩
  · cases succUniq H g₂ xy
    cases succUniq H g₁ h₂
    cases succUniq H g₀ h₁
    exact .inl h₀
  cases succUniq H g₂ ty
  cases succUniq H g₁ xt
  cases succUniq H g₀ h₂
  exact .inr ⟨p₀,h₀,h₁⟩

theorem OneTwo.notBaseRight (p : OneTwo x y) : ¬ (void y ∨ lim y) := by
  intro hy
  have s : ∃ t, succ t y := p.elim (fun h => ⟨x,h⟩) (fun ⟨t,_,ty⟩ => ⟨t,ty⟩)
  obtain ⟨t,ty⟩ := s
  exact hy.elim (fun zy => zy t (succMem ty)) (fun ly => ly.2 ⟨t,ty⟩)

theorem TripleRank.notBaseOneTwoPred (H : ZF V) (hw : omega w) (zz : void z)
    (rank : TripleRank w a z y) (near : OneTwo x y) : ¬ (void x ∨ lim x) := by
  obtain ⟨p,hp,_⟩ := rank.preStep H hw zz
  obtain ⟨b,c,pb,bc,cy⟩ := hp
  rcases near with xy|⟨t,xt,ty⟩
  · have e := succUniq H cy xy
    subst x
    exact (show OneTwo b c from .inl bc).notBaseRight
  have e := succUniq H cy ty
  subst t
  have eq := succUniq H bc xt
  subst x
  exact (show OneTwo p b from .inl pb).notBaseRight

theorem TripleRank.noOneTwo (H : ZF V) (hw : omega w) (zz : void z) (ha : ord a)
    (ya : y ∈ a) (rx : TripleRank w a z x) (ry : TripleRank w a z y) : ¬ OneTwo x y := by
  intro near
  let bad := fun y => ∃ x, TripleRank w a z x ∧ TripleRank w a z y ∧ OneTwo x y
  obtain ⟨u,ua,⟨v,rv,ru,vu⟩,earlier⟩ := firstExists H ha bad
    (ex (both (tripleRankF 2 3 4 0) (both (tripleRankF 2 3 4 1) (oneTwoF 0 1))))
    (push w (push a (fun _ => z))) (by intro; simp only [bad,exS,andS,tripleRankS,oneTwoS,push])
    ⟨y,ya,x,rx,ry,near⟩
  obtain ⟨p,pv,pb⟩ := rv.preStep H hw zz
  obtain ⟨q,qu,qb⟩ := ru.preStep H hw zz
  have pq := pv.shiftOneTwo H qu vu
  have rq := qb.resolve_left pq.notBaseRight
  have rp := pb.resolve_left (rq.notBaseOneTwoPred H hw zz pq)
  exact earlier q (tripleAbove ha ua qu) ⟨p,rp,rq,pq⟩

theorem AddressTrees.activeParentBelow (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ra : r ∈ a)
    (active : r = k ∨ r = i ∨ r = j)
    (par : PhysicalParent w a L W r m l n) : l ∈ k := by
  obtain ⟨lr,_,_,_,t,_,_,_,_,rt,lt⟩ := trees.parentType par
  have no := (tr _ _ _ lt).noOneTwo H trees.nats zz trees.height ra (tr _ _ _ rt)
  rcases active with rfl|rfl|rfl
  · exact lr
  · rcases (ki l).mp lr with lk|rfl
    · exact lk
    exact (no (.inl ki)).elim
  rcases (ij l).mp lr with li|rfl
  · rcases (ki l).mp li with lk|rfl
    · exact lk
    exact (no (.inr ⟨i,ki,ij⟩)).elim
  exact (no (.inl ij)).elim

#print axioms AddressTrees.activeParentBelow
end IU4102.Native
