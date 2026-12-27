import IU4102StreamMotion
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


def TransportedColumn (w I z o N L W U x i l q : V) : Prop :=
  ∃ m b p, rel U i m l ∧ rel N i m b ∧ TrialStream w I z o x b p ∧ StreamMotion w L W U i p q

def transportedColumnF (w I z o N L W U x i l q : Nat) : F :=
  ex (ex (ex (both (relF (U+3) (i+3) 2 (l+3)) (both (relF (N+3) (i+3) 2 1)
    (both (trialStreamF (w+3) (I+3) (z+3) (o+3) (x+3) 1 0)
      (streamMotionF (w+3) (L+3) (W+3) (U+3) (i+3) 0 (q+3)))))))

theorem transportedColumnS (s : Nat → V) (w I z o N L W U x i l q : Nat) :
    sat (transportedColumnF w I z o N L W U x i l q) s ↔
      TransportedColumn (s w) (s I) (s z) (s o) (s N) (s L) (s W) (s U) (s x) (s i) (s l) (s q) := by
  simp only [transportedColumnF,TransportedColumn,exS,andS,relS,trialStreamS,streamMotionS,push]

def TransportedDigit (w I z o N L W U x j d : V) : Prop :=
  (∃ i l n q, CellPosition w I z o N j i l n ∧ TransportedColumn w I z o N L W U x i l q ∧ val q n d) ∨
    (¬ Occupied w I z o N j) ∧ val x j d

def transportedDigitF (w I z o N L W U x j d : Nat) : F :=
  alt (ex (ex (ex (ex (both (cellPositionF (w+4) (I+4) (z+4) (o+4) (N+4) (j+4) 3 2 1)
    (both (transportedColumnF (w+4) (I+4) (z+4) (o+4) (N+4) (L+4) (W+4) (U+4) (x+4) 3 2 0) (valF 0 1 (d+4))))))))
    (both (.imp (occupiedF w I z o N j) .bot) (valF x j d))

theorem transportedDigitS (s : Nat → V) (w I z o N L W U x j d : Nat) :
    sat (transportedDigitF w I z o N L W U x j d) s ↔
      TransportedDigit (s w) (s I) (s z) (s o) (s N) (s L) (s W) (s U) (s x) (s j) (s d) := by
  simp only [transportedDigitF,TransportedDigit,orS,exS,andS,cellPositionS,transportedColumnS,valS,sat,Not,occupiedS,push]

theorem trialStreamUnique (H : ZF V)
    (l : TrialStream w I z o x b p) (r' : TrialStream w I z o x b q) : p = q :=
  graphValUnique H l.1 r'.1 fun n t => (l.2 n t).trans (r'.2 n t).symm

theorem transportedColumn (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (gx : maps x w w) (ia : i ∈ a) (lw : l ∈ w) :
    ∃ q, maps q w w ∧ ∀ t, TransportedColumn w I z o N L W U x i l t ↔ t = q := by
  obtain ⟨m,ml⟩ := per.ontoAt ia lw
  obtain ⟨b,mb⟩ := bank.slot ia (per.types ml).2.1
  obtain ⟨p,gp,ep⟩ := trialStream H trees.nats num gx (bank.typeOf mb).2.2
  obtain ⟨q,gq,eq⟩ := per.streamMotion H trees ia gp
  refine ⟨q,gq,fun t => ⟨?_,fun tq => ⟨m,b,p,ml,mb,(ep p).mpr rfl,(eq t).mpr tq⟩⟩⟩
  rintro ⟨m',b',p',ml',mb',stream,mv⟩
  have same := per.distinct ml' ml
  subst m'
  have e' := bank.single mb' mb
  subst b'
  exact (eq t).mp (((ep p').mp stream) ▸ mv)

theorem transportedDigit (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (gx : maps x w w) (jw : j ∈ w) :
    ∃ d, d ∈ w ∧ ∀ t, TransportedDigit w I z o N L W U x j t ↔ t = d := by
  by_cases occ : Occupied w I z o N j
  · obtain ⟨i,l,n,pos⟩ := occ
    obtain ⟨_,ia,lw,nw⟩ := pos.extent bank
    obtain ⟨q,gq,eq⟩ := transportedColumn H num bank per trees gx ia lw
    obtain ⟨d,nd⟩ := total gq nw
    refine ⟨d,(typed gq nd).2,fun t => ⟨?_,fun td =>
      .inl ⟨i,l,n,q,pos,(eq q).mpr rfl,td.symm ▸ nd⟩⟩⟩
    rintro (⟨i',l',n',q',pos',mv,nt⟩|⟨no,_⟩)
    · obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
      exact unique gq (((eq q').mp mv) ▸ nt) nd
    exact (no ⟨i,l,n,pos⟩).elim
  obtain ⟨d,jd⟩ := total gx jw
  refine ⟨d,(typed gx jd).2,fun t => ⟨?_,fun td => .inr ⟨occ,td.symm ▸ jd⟩⟩⟩
  rintro (⟨i,l,n,_,pos,_⟩|⟨_,jt⟩)
  · exact (occ ⟨i,l,n,pos⟩).elim
  exact unique gx jt jd


end IU4102.Native
