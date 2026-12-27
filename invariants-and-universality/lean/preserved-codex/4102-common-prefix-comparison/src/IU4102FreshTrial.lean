import IU4102TrialDigits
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

def OppositeDigits (w I z o x m l : V) : Prop :=
  ∃ n u v, n ∈ w ∧ TrialDigit w I z o x m n u ∧ TrialDigit w I z o x l n v ∧
    void u ∧ ¬ void v

def oppositeDigitsF (w I z o x m l : Nat) : F :=
  ex (ex (ex (both (.mem 2 (w+3))
    (both (trialDigitF (w+3) (I+3) (z+3) (o+3) (x+3) (m+3) 2 1)
    (both (trialDigitF (w+3) (I+3) (z+3) (o+3) (x+3) (l+3) 2 0)
    (both (voidF 1) (.imp (voidF 0) .bot)))))))

theorem oppositeDigitsS (s : Nat → V) (w I z o x m l : Nat) :
    sat (oppositeDigitsF w I z o x m l) s ↔
      OppositeDigits (s w) (s I) (s z) (s o) (s x) (s m) (s l) := by
  simp only [oppositeDigitsF,OppositeDigits,exS,andS,sat,trialDigitS,voidS,Not,push]

theorem freshTrial (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gx : maps x w w) (kw : k ∈ w) (mw : m ∈ w) (lw : l ∈ w) (ne : m ≠ l) :
    ∃ y, maps y w w ∧ SameWord x y k ∧ OppositeDigits w I z o y m l := by
  obtain ⟨d,dw,bound⟩ := finiteColumnBound H hw num kw
  obtain ⟨i,iw,first⟩ := firstNumber H hw num mw dw
  obtain ⟨j,jw,second⟩ := firstNumber H hw num lw dw
  have fi := (first i).mpr rfl
  have sj := (second j).mpr rfl
  have ij : i ≠ j := by
    intro e
    subst j
    exact ne (num.unique _ m d l d fi.2.1 sj.2.1).1
  obtain ⟨b,bw,zb⟩ := hw.1.1
  obtain ⟨c,cw,bc⟩ := hw.1.2 b bw
  obtain ⟨r,gr,ib,one⟩ := changeDigit H gx iw bw
  obtain ⟨y,gy,jc,two'⟩ := changeDigit H gr jw cw
  refine ⟨y,gy,?_,d,b,c,dw,⟨i,fi,(two' i ij b).mp ib⟩,⟨j,sj,jc⟩,zb,
    fun e => e b (succMem bc)⟩
  intro t v tk
  have ni : t ≠ i := fun e => noSelfMem H d (bound i m d (e ▸ tk) fi.2.1)
  have nj : t ≠ j := fun e => noSelfMem H d (bound j l d (e ▸ tk) sj.2.1)
  exact (one t ni v).trans (two' t nj v)

theorem trialOpen (H : ZF V) (hw : omega w) (test : OppositeDigits w I z o x m l) :
    ∃ k, k ∈ w ∧ ∀ y, SameWord x y k → OppositeDigits w I z o y m l := by
  obtain ⟨n,u,v,nw,⟨i,fi,iu⟩,⟨j,sj,jv⟩,zu,nv⟩ := test
  obtain ⟨b,bw,ib⟩ := hw.1.2 i fi.1
  obtain ⟨c,cw,jc⟩ := hw.1.2 j sj.1
  obtain ⟨k,kw,bk,ck⟩ := jointLength H hw bw cw
  exact ⟨k,kw,fun _ same =>
    ⟨n,u,v,nw,⟨i,fi,(same i u (bk i (succMem ib))).mp iu⟩,
      ⟨j,sj,(same j v (ck j (succMem jc))).mp jv⟩,zu,nv⟩⟩

def FreeColumns (w I z o x : V) : Prop :=
  ∀ m l, m ∈ w → l ∈ w → m ≠ l → OppositeDigits w I z o x m l

def TrialTest (w I z o j x : V) : Prop :=
  ∀ m l, PairNumber I z o j m l → m ≠ l → OppositeDigits w I z o x m l

def trialTestF (w I z o j x : Nat) : F :=
  .all (.all (.imp (rosterNumberF (I+2) (z+2) (o+2) (j+2) 1 0) (.imp (.imp (.eq 1 0) .bot)
    (oppositeDigitsF (w+2) (I+2) (z+2) (o+2) (x+2) 1 0))))

theorem trialTestS (s : Nat → V) (w I z o j x : Nat) :
    sat (trialTestF w I z o j x) s ↔
      TrialTest (s w) (s I) (s z) (s o) (s j) (s x) := by
  simp only [trialTestF,TrialTest,sat,rosterNumberS,Ne,Not,oppositeDigitsS,push]

def TrialSet (w I z o j U : V) : Prop :=
  ∀ x, x ∈ U ↔ maps x w w ∧ TrialTest w I z o j x

def trialSetF (w I z o j U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (mapsF 0 (w+1) (w+1))
    (trialTestF (w+1) (I+1) (z+1) (o+1) (j+1) 0)))

theorem trialSetS (s : Nat → V) (w I z o j U : Nat) :
    sat (trialSetF w I z o j U) s ↔
      TrialSet (s w) (s I) (s z) (s o) (s j) (s U) := by
  simp only [trialSetF,TrialSet,sat,iffS,andS,mapsS,trialTestS,push]



end IU4102.Native
