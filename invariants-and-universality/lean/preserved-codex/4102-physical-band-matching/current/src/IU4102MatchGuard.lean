import IU4102MatchTransport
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



def PrefixBanks (w N u v k r : V) : Prop :=
  ∃ t b c U R, val v r t ∧
    val u t b ∧
    val v t c ∧
    ActionPair w N u v U b ∧
    ActionPair w N u v R c ∧
    BankBelow U R k

def prefixBanksF (w N u v k r : Nat) : F :=
  (ex (ex (ex (ex (ex (both (valF (v+5) (r+5) 4)
    (both (valF (u+5) 4 3)
    (both (valF (v+5) 4 2)
    (both (actionPairF (w+5) (N+5) (u+5) (v+5) 1 3)
    (both (actionPairF (w+5) (N+5) (u+5) (v+5) 0 2)
    (bankBelowF 1 0 (k+5))))))))))))

theorem prefixBanksS (ρ : Nat → V) (w N u v k r : Nat) :
    sat (prefixBanksF w N u v k r) ρ ↔ PrefixBanks (ρ w) (ρ N) (ρ u) (ρ v) (ρ k) (ρ r) := by
  simp only [prefixBanksF,PrefixBanks,exS,andS,valS,actionPairS,bankBelowS,push]

def CodedWindow (w a L W N u v k p₄ p₅ D₀ D₁ P : V) : Prop :=
  ∀ r, r ∈ P ↔ (maps r w w ∧ PackedPair w a L W N u v p₄ p₅ D₀ D₁ r) ∧ PrefixBanks w N u v k r

theorem codedWindow (H : ZF V) (w a L W N u v k p₄ p₅ D₀ D₁ : V) :
    ∃ P, CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P := by
  obtain ⟨T,read⟩ := packSpace H w a L W N u v p₄ p₅ D₀ D₁
  obtain ⟨P,ev⟩ := sep H T (PrefixBanks w N u v k)
    (prefixBanksF 1 2 3 4 5 0) (push w (push N (push u (push v (fun _ => k)))))
    (by intro; simp only [prefixBanksS,push])
  exact ⟨P,fun r => (ev r).trans (and_congr (read r) Iff.rfl)⟩

theorem ActionPair.sameSlot (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (p : ActionPair w N u v U b) (q : ActionPair w N u v R b) (ia : i ∈ a)
    (mw : m ∈ w) : rel U i m n ↔ rel R i m n := by
  obtain ⟨_,_,_,bx,_,_,ax,_⟩ := p
  obtain ⟨_,_,_,bx',_,_,ax',_⟩ := q
  cases unique prod.fst bx bx'
  obtain ⟨c,mc⟩ := bank.slot ia mw
  exact (ax.slot num bank mc).symm.trans (ax'.slot num bank mc)

theorem PrefixBanks.agree (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (pre : PrefixBanks w N u v k r) (rt : val v r t) (tb : val u t b) (tc : val v t c)
    (act₀ : TreeAction w a L W U₀) (act₁ : TreeAction w a L W U₁)
    (p : ActionPair w N u v U₀ b) (q : ActionPair w N u v U₁ c) :
    BankBelow U₀ U₁ k := by
  obtain ⟨_,_,_,_,_,rt',tb',tc',p',q',law⟩ := pre
  cases unique prod.snd rt rt'
  cases unique prod.fst tb tb'
  cases unique prod.snd tc tc'
  intro i ik m n
  constructor
  · intro mn
    obtain ⟨ia,mw,_⟩ := act₀.types mn
    exact (q.sameSlot num bank prod q' ia mw).mpr ((law i ik m n).mp
      ((p.sameSlot num bank prod p' ia mw).mp mn))
  intro mn
  obtain ⟨ia,mw,_⟩ := act₁.types mn
  exact (p.sameSlot num bank prod p' ia mw).mpr ((law i ik m n).mpr
    ((q.sameSlot num bank prod q' ia mw).mp mn))

theorem CodedWindow.pack (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (H : ZF V) (prod : StreamProduct w u v)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d)
    (gs : maps s w w) :
    ∃ r t b c, r ∈ P ∧ val u r s ∧ val v r t ∧ val u t b ∧ val v t c ∧
      ActionPair w N u v U₀ b ∧ ActionPair w N u v U₁ c := by
  obtain ⟨b,gb,left⟩ := win.move₀.per.pack H num bank prod
  obtain ⟨c,gc,right'⟩ := win.move₁.per.pack H num bank prod
  obtain ⟨t,tb,tc⟩ := prod.pair _ _ gb gc
  obtain ⟨r,rs,rt⟩ := prod.pair _ _ gs (typed prod.fst tb).1
  exact ⟨r,t,b,c,(spec _).mpr ⟨⟨(typed prod.fst rs).1,s,t,b,c,Y₀,Y₁,rs,rt,tb,tc,win.code₀,
    win.code₁,⟨U₀,win.move₀.per,left,win.move₀.acts⟩,⟨U₁,win.move₁.per,right',win.move₁.acts⟩⟩,
    t,b,c,U₀,U₁,rt,tb,tc,left,right',win.prefixEq⟩,rs,rt,tb,tc,left,right'⟩


end IU4102.Native
