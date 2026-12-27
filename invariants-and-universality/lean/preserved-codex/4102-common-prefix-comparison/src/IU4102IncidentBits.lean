import IU4102WordObservers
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

def Incident (c b : V) : Prop :=
  ∃ r, val c r b

def incidentF (c b : Nat) : F :=
  ex (valF (c+1) 0 (b+1))

theorem incidentS (s : Nat → V) (c b : Nat) :
    sat (incidentF c b) s ↔
      Incident (s c) (s b) := by
  simp only [incidentF,Incident,exS,valS,push]

def WingBit (D T i c₀ c₁ p₀ p₁ q₀ q₁ n b : V) : Prop :=
  ∃ r u, SharedIndex c₀ c₁ r b ∧ val p₁ n u ∧
    ((∃ m, MemberPair p₀ p₁ q₀ q₁ m n ∧ LinkBit D i m r) ∨
      ((¬ ∃ m, MemberPair p₀ p₁ q₀ q₁ m n) ∧ LinkBit T i u b))

def wingBitF (D T i c₀ c₁ p₀ p₁ q₀ q₁ n b : Nat) : F :=
  ex (ex (both (sharedIndexF (c₀+2) (c₁+2) 1 (b+2)) (both (valF (p₁+2) (n+2) 0)
    (alt (ex (both (memberPairF (p₀+3) (p₁+3) (q₀+3) (q₁+3) 0 (n+3))
      (linkBitF (D+3) (i+3) 0 2)))
    (both (.imp (ex (memberPairF (p₀+3) (p₁+3) (q₀+3) (q₁+3) 0 (n+3))) .bot)
      (linkBitF (T+2) (i+2) 0 (b+2)))))))

theorem wingBitS (s : Nat → V) (D T i c₀ c₁ p₀ p₁ q₀ q₁ n b : Nat) :
    sat (wingBitF D T i c₀ c₁ p₀ p₁ q₀ q₁ n b) s ↔
      WingBit (s D) (s T) (s i) (s c₀) (s c₁) (s p₀) (s p₁) (s q₀) (s q₁) (s n) (s b) := by
  simp only [wingBitF,WingBit,exS,andS,sharedIndexS,valS,orS,memberPairS,linkBitS,sat,Not,push]

def MiddleBit (D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n b : V) : Prop :=
  WingBit D₀ D₂ i c₃ c₀ p₂ p₀ q₂ q₀ n b ∨ WingBit D₁ D₂ i c₄ c₁ p₃ p₁ q₃ q₁ n b ∨
    (¬ Incident c₀ b) ∧ (¬ Incident c₁ b) ∧ LinkBit D₂ i n b

def middleBitF (D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n b : Nat) : F :=
  alt (wingBitF D₀ D₂ i c₃ c₀ p₂ p₀ q₂ q₀ n b) (alt (wingBitF D₁ D₂ i c₄ c₁ p₃ p₁ q₃ q₁ n b)
    (both (.imp (incidentF c₀ b) .bot) (both (.imp (incidentF c₁ b) .bot)
      (linkBitF D₂ i n b))))

theorem middleBitS (s : Nat → V) (D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n b : Nat) :
    sat (middleBitF D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ n b) s ↔
      MiddleBit (s D₀) (s D₁) (s D₂) (s i) (s c₀) (s c₁) (s c₃) (s c₄) (s p₀) (s p₁) (s p₂) (s p₃) (s q₀) (s q₁) (s q₂) (s q₃) (s n) (s b) := by
  simp only [middleBitF,MiddleBit,orS,wingBitS,andS,sat,Not,incidentS,linkBitS]

theorem SharedIndex.fixedLeft (g : maps c₀ w w) (h' : inj c₁)
    (l : SharedIndex c₀ c₁ m b) (r' : SharedIndex c₀ c₁ n b) : m = n := by
  obtain ⟨i,im,ib⟩ := l
  obtain ⟨j,jn,jb⟩ := r'
  exact unique g im ((h' j i b jb ib) ▸ jn)

theorem WingBit.incident (bit : WingBit D T i c₀ c₁ p₀ p₁ q₀ q₁ n b) : Incident c₁ b := by
  obtain ⟨r,_,⟨s,_,sb⟩,_⟩ := bit
  exact ⟨s,sb⟩

theorem ApartRows.excludes (apart : ApartRows c₀ c₁) (first : Incident c₀ b) :
    ¬ Incident c₁ b := by
  obtain ⟨m,mb⟩ := first
  rintro ⟨n,nb⟩
  exact apart m n b mb nb

theorem WingBit.copy (gp : maps p₁ w w) (group : InGroup p₁ m n)
    (bit : WingBit D T i c₀ c₁ p₀ p₁ q₀ q₁ m b) : WingBit D T i c₀ c₁ p₀ p₁ q₀ q₁ n b := by
  obtain ⟨z',mz,nz⟩ := group
  obtain ⟨r,u,sh,mu,hit⟩ := bit
  have eq := unique gp mu mz
  subst u
  refine ⟨r,z',sh,nz,?_⟩
  rcases hit with ⟨s,⟨a,d,sa,md,ad⟩,test⟩|⟨miss,test⟩
  · exact .inl ⟨s,⟨a,d,sa,(unique gp mz md) ▸ nz,ad⟩,test⟩
  refine .inr ⟨?_,test⟩
  rintro ⟨s,a,d,sa,nd,ad⟩
  exact miss ⟨s,a,d,sa,(unique gp nz nd) ▸ mz,ad⟩

theorem WingBit.cross (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (mid : PairSide w a L W k i j c₁ p₁ q₁ e₁ True local₁)
    (bits : ClassBits D i c₀ p₀) (pair' : MemberPair p₀ p₁ q₀ q₁ m n)
    (sh : SharedIndex c₀ c₁ r b) :
    LinkBit D i m r ↔ WingBit D T i c₀ c₁ p₀ p₁ q₀ q₁ n b := by
  constructor
  · intro hit
    obtain ⟨_,u,_,nu,_⟩ := id pair'
    exact ⟨r,u,sh,nu,.inl ⟨m,pair',hit⟩⟩
  rintro ⟨s,u,sh',_,⟨m',mp,hit⟩|⟨miss,_⟩⟩
  · have eq := sh'.fixedLeft left.common.labels mid.common.single sh
    subst s
    obtain ⟨t,tr,_⟩ := sh
    obtain ⟨v,d,mv,nd,vd⟩ := pair'
    obtain ⟨v',d',mv',nd',vd'⟩ := mp
    have eq' := unique mid.classes.labels nd' nd
    subst d'
    have vv := vd'.fixedLeft left.sharedClasses.labels mid.sharedClasses.single vd
    exact (bits m' m r ⟨v,vv ▸ mv',mv⟩ ⟨t,tr,tr⟩).mp hit
  exact (miss ⟨m,pair'⟩).elim


end IU4102.Native
