import IU4102AllHeightPairSystems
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

def ColumnBound (w I z o k : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ j m n, j ∈ k → PairNumber I z o j m n → n ∈ d

def columnBoundF (w I z o k : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.imp (.mem 2 (k+4))
    (.imp (rosterNumberF (I+4) (z+4) (o+4) 2 1 0) (.mem 0 3)))))))

theorem columnBoundS (s : Nat → V) (w I z o k : Nat) :
    sat (columnBoundF w I z o k) s ↔
      ColumnBound (s w) (s I) (s z) (s o) (s k) := by
  simp only [columnBoundF,ColumnBound,exS,andS,sat,rosterNumberS,push]

theorem finiteColumnBound (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (kw : k ∈ w) :
    ColumnBound w I z o k := by
  refine stepInduction H hw (ColumnBound w I z o) (columnBoundF 1 2 3 4 0)
    (push w (push I (push z fun _ => o))) (by intro; simp only [columnBoundS,push]) ?_ ?_ k kw
  · exact fun i iw zi => ⟨i,iw,fun j _ _ ji _ => (zi j ji).elim⟩
  rintro i j iw _ ij ⟨d,dw,old⟩
  obtain ⟨m,n,_,nw,trial⟩ := num.decode i iw
  obtain ⟨l,lw,nl⟩ := hw.1.2 n nw
  obtain ⟨b,bw,db,lb⟩ := jointLength H hw dw lw
  refine ⟨b,bw,?_⟩
  intro h s t hj hst
  rcases (ij h).mp hj with hi|rfl
  · exact db t (old h s t hi hst)
  · exact (num.unique _ m n s t trial hst).2 ▸ lb n (succMem nl)

def TrialDigit (w I z o x m n v : V) : Prop :=
  ∃ j, FirstNumber w I z o m n j ∧ val x j v

def trialDigitF (w I z o x m n v : Nat) : F :=
  ex (both (firstNumberF (w+1) (I+1) (z+1) (o+1) (m+1) (n+1) 0) (valF (x+1) 0 (v+1)))

theorem trialDigitS (s : Nat → V) (w I z o x m n v : Nat) :
    sat (trialDigitF w I z o x m n v) s ↔
      TrialDigit (s w) (s I) (s z) (s o) (s x) (s m) (s n) (s v) := by
  simp only [trialDigitF,TrialDigit,exS,andS,firstNumberS,valS,push]

theorem trialFunctional (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gx : maps x w w) (mw : m ∈ w) (nw : n ∈ w) :
    ∃ u, u ∈ w ∧ ∀ v, TrialDigit w I z o x m n v ↔ v = u := by
  obtain ⟨j,jw,key⟩ := firstNumber H hw num mw nw
  obtain ⟨u,ju⟩ := total gx jw
  refine ⟨u,(typed gx ju).2,fun v => ⟨?_,fun e => ⟨j,(key j).mpr rfl,e.symm ▸ ju⟩⟩⟩
  rintro ⟨l,kl,lv⟩
  exact unique gx (((key l).mp kl) ▸ lv) ju

theorem trialSingle (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gx : maps x w w) (mw : m ∈ w) (nw : n ∈ w)
    (tu : TrialDigit w I z o x m n u) (tv : TrialDigit w I z o x m n v) : u = v := by
  obtain ⟨_,_,eq⟩ := trialFunctional H hw num gx mw nw
  exact ((eq u).mp tu).trans ((eq v).mp tv).symm

theorem changeDigit (H : ZF V) (gx : maps x w w) (iw : i ∈ w) (vw : v ∈ w) :
    ∃ y, maps y w w ∧ val y i v ∧ ∀ j, j ≠ i → ∀ h, val x j h ↔ val y j h := by
  obtain ⟨J,sing⟩ := H.2.2.2.1 i i
  obtain ⟨y,act,fy⟩ := editsExist H gx J v
  have gy : maps y w w := by
    apply retype fy
    intro j u ju
    rcases editsVal act ju with ⟨t,jt,⟨_,rfl⟩|⟨_,rfl⟩⟩
    · exact vw
    · exact (typed gx jt).2
  obtain ⟨b,ib⟩ := total gy iw
  refine ⟨y,gy,(editedAt sing act ib) ▸ ib,?_⟩
  intro j ne h
  constructor
  · intro jh
    obtain ⟨c,jc⟩ := total gy (typed gx jh).1
    have same := editedAway sing ne act jc
    exact (unique gx same jh) ▸ jc
  exact editedAway sing ne act


end IU4102.Native
