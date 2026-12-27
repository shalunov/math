import IU4102TailBijection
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

def RowTest (O h x : V) : Prop :=
  ∀ n j, val h n j → row O j x

def rowTestF (O h x : Nat) : F :=
  .all (.all (.imp (valF (h+2) 1 0) (rowF (O+2) 0 (x+2))))

theorem rowTestS (s : Nat → V) (O h x : Nat) :
    sat (rowTestF O h x) s ↔
      RowTest (s O) (s h) (s x) := by
  simp only [rowTestF,RowTest,sat,valS,rowS,push]

def FiniteRead (w O r : V) : Prop :=
  ∀ x y k, val r x y → k ∈ w → row O k y →
    ∃ h, history w h ∧ RowTest O h x ∧
      ∀ u v, val r u v → RowTest O h u → row O k v

def LAtom (σ i j : V) : Prop :=
  val σ j i

def lAtomF (σ i j : Nat) : F :=
  valF σ j i

theorem lAtomS (s : Nat → V) (σ i j : Nat) :
    sat (lAtomF σ i j) s ↔
      LAtom (s σ) (s i) (s j) := by
  simp only [lAtomF,LAtom,valS]

def EConjunction (σ τ i j : V) : Prop :=
  ∃ h n k, val τ h i ∧ val h n k ∧ val σ k j

def eConjunctionF (σ τ i j : Nat) : F :=
  ex (ex (ex (both (valF (τ+3) 2 (i+3)) (both (valF 2 1 0) (valF (σ+3) 0 (j+3))))))

theorem eConjunctionS (s : Nat → V) (σ τ i j : Nat) :
    sat (eConjunctionF σ τ i j) s ↔
      EConjunction (s σ) (s τ) (s i) (s j) := by
  simp only [eConjunctionF,EConjunction,exS,andS,valS,push]

def MOutput (O r τ k i : V) : Prop :=
  ∃ h, val τ h i ∧ ∀ x y, val r x y → RowTest O h x → row O k y

def mOutputF (O r τ k i : Nat) : F :=
  ex (both (valF (τ+1) 0 (i+1)) (.all (.all (.imp (valF (r+3) 1 0)
    (.imp (rowTestF (O+3) 2 1) (rowF (O+3) (k+3) 0))))))

theorem mOutputS (s : Nat → V) (O r τ k i : Nat) :
    sat (mOutputF O r τ k i) s ↔
      MOutput (s O) (s r) (s τ) (s k) (s i) := by
  simp only [mOutputF,MOutput,exS,andS,valS,sat,rowTestS,rowS,push]

theorem historyLayers (H : ZF V) (hw : omega w) (ad : AD w) :
    ∃ σ τ, maps σ w w ∧ inj σ ∧ graph τ (history w) (el w) ∧ inj τ ∧ ApartRows σ τ := by
  obtain ⟨I,gI,iI⟩ := historyIndex H hw ad
  obtain ⟨_,σ,rich⟩ := richDigits H hw ad
  obtain ⟨b,gb,ib⟩ := rich.spare
  obtain ⟨τ,gτ,read⟩ := codedGraph (T := el w) H (graphDomain H gI)
    (fun h i => ∃ k, val I h k ∧ val b k i)
    (ex (both (valF 3 2 0) (valF 4 0 1))) (push I fun _ => b)
    (by intros; simp only [exS,andS,valS,push])
    (by
      intro h hh
      obtain ⟨k,hk⟩ := total gI hh
      obtain ⟨i,ki⟩ := total gb (typed gI hk).2
      refine ⟨i,(typed gb ki).2.1,fun j => ⟨?_,fun e => ⟨k,hk,e.symm ▸ ki⟩⟩⟩
      rintro ⟨l,hl,lj⟩
      exact unique gb ((unique gI hl hk) ▸ lj) ki)
  refine ⟨σ,τ,rich.mark,rich.inject,gτ,?_,?_⟩
  · intro h g i hi gi
    obtain ⟨_,k,hk,ki⟩ := (read h i).mp hi
    obtain ⟨_,l,gl,li⟩ := (read g i).mp gi
    exact iI h g k hk ((ib l k i li ki) ▸ gl)
  · intro k h i ki hi
    obtain ⟨_,l,_,li⟩ := (read h i).mp hi
    exact (typed gb li).2.2 ⟨k,ki⟩


end IU4102.Native
