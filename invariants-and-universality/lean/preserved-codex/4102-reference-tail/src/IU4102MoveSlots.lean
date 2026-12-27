import IU4102GlobalAlternative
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


def Exchange (a b x y : V) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ y = x)

def exchangeF (a b x y : Nat) : F :=
  alt (both (.eq x a) (.eq y b)) (alt (both (.eq x b) (.eq y a))
    (both (.imp (.eq x a) .bot) (both (.imp (.eq x b) .bot) (.eq y x))))

theorem exchangeS (s : Nat → V) (a b x y : Nat) :
    sat (exchangeF a b x y) s ↔
      Exchange (s a) (s b) (s x) (s y) := by
  simp only [exchangeF,Exchange,orS,andS,sat,Ne,Not]

omit [Membership V V] in
theorem Exchange.rev (e' : Exchange a b x y) : Exchange a b y x := by
  rcases e' with ⟨xa,yb⟩|⟨xb,ya⟩|⟨na,nb,rfl⟩
  · exact .inr (.inl ⟨yb,xa⟩)
  · exact .inl ⟨ya,xb⟩
  exact .inr (.inr ⟨na,nb,rfl⟩)

theorem exchange (H : ZF V) (aw : a ∈ w) (bw : b ∈ w) :
    ∃ p, SlotPermutation w p ∧ ∀ x y, val p x y ↔ x ∈ w ∧ Exchange a b x y := by
  obtain ⟨p,gp,rp⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (Exchange a b) (exchangeF 2 3 1 0) (push a fun _ => b)
    (by intros; simp only [exchangeS,push]) (by
      intro x xw
      by_cases xa : x = a
      · refine ⟨b,bw,fun v => ⟨?_,fun eq => .inl ⟨xa,eq⟩⟩⟩
        rintro (⟨_,vb⟩|⟨xb,va⟩|⟨na,_⟩)
        · exact vb
        · exact va.trans (xa.symm.trans xb)
        exact (na xa).elim
      by_cases xb : x = b
      · refine ⟨a,aw,fun v => ⟨?_,fun eq => .inr (.inl ⟨xb,eq⟩)⟩⟩
        rintro (⟨ax,_⟩|⟨_,va⟩|⟨_,nb,_⟩)
        · exact (xa ax).elim
        · exact va
        exact (nb xb).elim
      exact ⟨x,xw,fun v => ⟨fun h' => ((h'.resolve_left fun h => xa h.1).resolve_left
        fun h => xb h.1).2.2,fun eq => .inr (.inr ⟨xa,xb,eq⟩)⟩⟩)
  have rev {x y : V} (xy : val p x y) : val p y x :=
    (rp y x).mpr ⟨(typed gp xy).2,((rp x y).mp xy).2.rev⟩
  exact ⟨p,⟨gp,fun _ _ _ xz yz => unique gp (rev xz) (rev yz),fun _ xw => by
    obtain ⟨y,xy⟩ := total gp xw
    exact ⟨y,rev xy⟩⟩,rp⟩

theorem SlotPermutation.chainMap (H : ZF V) (gf : SlotPermutation w f) (gg : SlotPermutation w g) :
    ∃ h, SlotPermutation w h ∧ ∀ x y, val h x y ↔ ∃ v, val f x v ∧ val g v y := by
  obtain ⟨h,gh,rh⟩ := chain H gf.1 gg.1
  refine ⟨h,⟨gh,?_,?_⟩,rh⟩
  · intro x y v xv yv
    obtain ⟨a,xa,av⟩ := (rh x v).mp xv
    obtain ⟨b,yb,bv⟩ := (rh y v).mp yv
    exact gf.2.1 x y a xa ((gg.2.1 a b v av bv).symm ▸ yb)
  intro y yw
  obtain ⟨v,vy⟩ := gg.2.2 y yw
  obtain ⟨x,xv⟩ := gf.2.2 v (typed gg.1 vy).1
  exact ⟨x,(rh x y).mpr ⟨v,xv,vy⟩⟩

def MovesPast (w k : V) : Prop :=
  ∀ l, l ∈ w → ∃ f, SlotPermutation w f ∧ ∀ x y, val f x y → x ∈ k → y ∉ l

def movesPastF (w k : Nat) : F :=
  .all (.imp (.mem 0 (w+1)) (ex (both (permutationF (w+2) 0)
    (.all (.all (.imp (valF 2 1 0) (.imp (.mem 1 (k+4)) (.imp (.mem 0 3) .bot))))))))

theorem movesPastS (s : Nat → V) (w k : Nat) :
    sat (movesPastF w k) s ↔
      MovesPast (s w) (s k) := by
  simp only [movesPastF,MovesPast,sat,exS,andS,permutationS,valS,Not,push]

theorem movesPast (H : ZF V) (hw : omega w) (kw : k ∈ w) : MovesPast w k := by
  refine stepInduction H hw (MovesPast w) (movesPastF 1 0) (fun _ => w)
    (by intro; simp only [movesPastS,push]) ?_ ?_ k kw
  · intro i _ zi l _
    obtain ⟨U,act,_⟩ := identityAction H w w w w
    obtain ⟨j,jw,_⟩ := hw.1.1
    obtain ⟨f,uf⟩ := total act.family jw
    exact ⟨f,(typed act.family uf).2,fun x _ _ xi => (zi x xi).elim⟩
  intro i j iw _ ij prev l lw
  obtain ⟨b,bw,lb⟩ := hw.1.2 l lw
  obtain ⟨f,gf,far⟩ := prev b bw
  obtain ⟨u,iu⟩ := total gf.1 iw
  obtain ⟨p,gp,rp⟩ := exchange H (typed gf.1 iu).2 lw
  obtain ⟨g,gg,rg⟩ := gf.chainMap H gp
  refine ⟨g,gg,?_⟩
  intro x y xy xj yl
  obtain ⟨v,xv,vy⟩ := (rg x y).mp xy
  rcases (ij x).mp xj with xi|rfl
  · have vb := far x v xv xi
    rcases ((rp v y).mp vy).2 with ⟨_,rfl⟩|⟨rfl,_⟩|⟨_,_,rfl⟩
    · exact noSelfMem H y yl
    · exact vb (succMem lb)
    exact vb ((lb y).mpr (.inl yl))
  have vu := unique gf.1 xv iu
  have vl := (rp v l).mpr ⟨(typed gf.1 xv).2,.inl ⟨vu,rfl⟩⟩
  exact noSelfMem H l ((unique gp.1 vy vl) ▸ yl)

end IU4102.Native
