import IU4102SimpleRealization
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


def CellPosition (w I z o N j i m n : V) : Prop :=
  n ∈ w ∧ ∃ b, rel N i m b ∧ FirstNumber w I z o b n j

def cellPositionF (w I z o N j i m n : Nat) : F :=
  both (.mem n w) (ex (both (relF (N+1) (i+1) (m+1) 0)
    (firstNumberF (w+1) (I+1) (z+1) (o+1) 0 (n+1) (j+1))))

theorem cellPositionS (s : Nat → V) (w I z o N j i m n : Nat) :
    sat (cellPositionF w I z o N j i m n) s ↔
      CellPosition (s w) (s I) (s z) (s o) (s N) (s j) (s i) (s m) (s n) := by
  simp only [cellPositionF,CellPosition,andS,sat,exS,relS,firstNumberS,push]

def Occupied (w I z o N j : V) : Prop :=
  ∃ i m n, CellPosition w I z o N j i m n

def occupiedF (w I z o N j : Nat) : F :=
  ex (ex (ex (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (j+3) 2 1 0)))

theorem occupiedS (s : Nat → V) (w I z o N j : Nat) :
    sat (occupiedF w I z o N j) s ↔
      Occupied (s w) (s I) (s z) (s o) (s N) (s j) := by
  simp only [occupiedF,Occupied,exS,cellPositionS,push]

theorem CellPosition.extent (bank : ColumnBank w a I z o e N) (pos : CellPosition w I z o N j i m n) :
    j ∈ w ∧ i ∈ a ∧ m ∈ w ∧ n ∈ w := by
  obtain ⟨nw,_,mb,key⟩ := pos
  exact ⟨key.1,(bank.typeOf mb).1,(bank.typeOf mb).2.1,nw⟩

theorem CellPosition.fixed (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (pos : CellPosition w I z o N j i m n) (pos' : CellPosition w I z o N j i' m' n') :
    i = i' ∧ m = m' ∧ n = n' := by
  obtain ⟨_,b,mb,key⟩ := pos
  obtain ⟨_,d,md,key'⟩ := pos'
  obtain ⟨rfl,eq⟩ := num.unique j b n d n' key.2.1 key'.2.1
  exact ⟨(bank.distinct num mb md).1,(bank.distinct num mb md).2,eq⟩

theorem CellPosition.digit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (pos : CellPosition w I z o N j i m n)
    (mb : rel N i m b) (x v : V) : TrialDigit w I z o x b n v ↔ val x j v := by
  obtain ⟨nw,d,md,key⟩ := pos
  have eq := bank.single md mb
  subst d
  obtain ⟨r,_,read⟩ := firstNumber H hw num (bank.typeOf mb).2.2 nw
  refine ⟨?_,fun h' => ⟨j,key,h'⟩⟩
  rintro ⟨l,kl,lv⟩
  exact (((read l).mp kl).trans ((read j).mp key).symm) ▸ lv

theorem ColumnBank.position (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ia : i ∈ a) (mw : m ∈ w) (nw : n ∈ w) : ∃ j, CellPosition w I z o N j i m n := by
  obtain ⟨b,mb⟩ := bank.slot ia mw
  obtain ⟨j,_,read⟩ := firstNumber H hw num (bank.typeOf mb).2.2 nw
  exact ⟨j,nw,b,mb,(read j).mpr rfl⟩

def RawSupply (w I z o N D j v : V) : Prop :=
  (∃ i m n u, CellPosition w I z o N j i m n ∧ rel D i m u ∧ SupplyDigit i u n v) ∨
    (¬ Occupied w I z o N j) ∧ void v

def rawSupplyF (w I z o N D j v : Nat) : F :=
  alt (ex (ex (ex (ex (both (cellPositionF (w+4) (I+4) (z+4) (o+4) (N+4) (j+4) 3 2 1)
    (both (relF (D+4) 3 2 0) (supplyDigitF 3 0 1 (v+4))))))))
    (both (.imp (occupiedF w I z o N j) .bot) (voidF v))

theorem rawSupplyS (s : Nat → V) (w I z o N D j v : Nat) :
    sat (rawSupplyF w I z o N D j v) s ↔
      RawSupply (s w) (s I) (s z) (s o) (s N) (s D) (s j) (s v) := by
  simp only [rawSupplyF,RawSupply,orS,exS,andS,cellPositionS,relS,supplyDigitS,sat,Not,occupiedS,voidS,push]

theorem rawSupply (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (raw : RawAddressData w a D) (j : V) :
    ∃ v, v ∈ w ∧ ∀ t, RawSupply w I z o N D j t ↔ t = v := by
  by_cases yes : Occupied w I z o N j
  · obtain ⟨i,m,n,pos⟩ := yes
    obtain ⟨_,ia,mw,nw⟩ := pos.extent bank
    obtain ⟨u,f,df,mu⟩ := raw.cellAt ia mw
    have gf := raw.roster df
    obtain ⟨v,vw,read⟩ := supplyDigit H hw (typed gf mu).2 nw
    refine ⟨v,vw,fun t => ⟨?_,fun eq =>
      .inl ⟨i,m,n,u,pos,⟨f,df,mu⟩,(read t).mpr eq⟩⟩⟩
    rintro (⟨i',m',n',u',pos',mu',sup⟩|⟨no,_⟩)
    · obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
      exact (read t).mp ((unique gf ((raw.readCell df).mp mu') mu) ▸ sup)
    exact (no ⟨i,m,n,pos⟩).elim
  obtain ⟨v,vw,zv⟩ := hw.1.1
  refine ⟨v,vw,fun t => ⟨?_,fun eq => .inr ⟨yes,eq.symm ▸ zv⟩⟩⟩
  rintro (⟨i,m,n,_,pos,_⟩|⟨_,zt⟩)
  · exact (yes ⟨i,m,n,pos⟩).elim
  exact emptyEq H zt zv


end IU4102.Native
