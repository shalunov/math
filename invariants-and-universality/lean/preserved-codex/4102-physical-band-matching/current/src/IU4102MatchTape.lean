import IU4102MatchBranch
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


def TapeCell (N U b y : V) : Prop :=
  (∃ i m, rel N i m b ∧ rel U i m y) ∨ ((¬ ∃ i m, rel N i m b) ∧ y = b)

def Tape (w N U x : V) : Prop := maps x w w ∧ ∀ b y, val x b y ↔ b ∈ w ∧ TapeCell N U b y

def tapeCellF (N U b y : Nat) : F :=
  alt (ex (ex (both (relF (N+2) 1 0 (b+2)) (relF (U+2) 1 0 (y+2)))))
    (both (.imp (ex (ex (relF (N+2) 1 0 (b+2)))) .bot) (.eq y b))

theorem tapeCellS (s : Nat → V) (N U b y : Nat) :
    sat (tapeCellF N U b y) s ↔ TapeCell (s N) (s U) (s b) (s y) := by
  simp only [tapeCellF,TapeCell,exS,andS,orS,sat,relS,push,Not]

def tapeF (w N U x : Nat) : F :=
  both (mapsF x w w) (.all (.all (iffF (valF (x+2) 1 0)
    (both (.mem 1 (w+2)) (tapeCellF (N+2) (U+2) 1 0)))))

theorem tapeS (s : Nat → V) (w N U x : Nat) :
    sat (tapeF w N U x) s ↔ Tape (s w) (s N) (s U) (s x) := by
  simp only [tapeF,Tape,iffS,mapsS,sat,andS,valS,tapeCellS,push]

theorem SlotBank.tape (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (per : SlotBank w a U) :
    ∃ x, Tape w N U x := by
  obtain ⟨x,gx,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (TapeCell N U) (tapeCellF 2 3 1 0) (push N fun _ => U)
    (by intros; simp only [tapeCellS,push]) (by
      intro b bw
      by_cases occ : ∃ i m, rel N i m b
      · obtain ⟨i,m,mb⟩ := occ
        obtain ⟨ia,mw,_⟩ := bank.typeOf mb
        obtain ⟨y,my'⟩ := per.defined ia mw
        refine ⟨y,(per.types my').2.2,fun v => ⟨?_,fun eq => .inl ⟨i,m,mb,eq.symm ▸ my'⟩⟩⟩
        rintro (⟨j,n,nb,nv⟩|⟨no,_⟩)
        · obtain ⟨rfl,rfl⟩ := bank.distinct num mb nb
          exact per.single nv my'
        exact (no ⟨i,m,mb⟩).elim
      refine ⟨b,bw,fun v => ⟨?_,fun eq => .inr ⟨occ,eq⟩⟩⟩
      rintro (⟨i,m,mb,_⟩|⟨_,eq⟩)
      · exact (occ ⟨i,m,mb⟩).elim
      exact eq)
  exact ⟨x,gx,read⟩

theorem Tape.slot (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (tape : Tape w N U x)
    (mb : rel N i m b) : val x b n ↔ rel U i m n := by
  refine ⟨?_,fun mn => (tape.2 b n).mpr ⟨(bank.typeOf mb).2.2,.inl ⟨i,m,mb,mn⟩⟩⟩
  intro bn
  rcases ((tape.2 b n).mp bn).2 with ⟨r,l,lb,ln⟩|⟨no,_⟩
  · obtain ⟨rfl,rfl⟩ := bank.distinct num mb lb
    exact ln
  exact (no ⟨i,m,mb⟩).elim

def SlotAt (N x i m n : V) : Prop := ∃ b, rel N i m b ∧ val x b n

def slotAtF (N x i m n : Nat) : F :=
  ex (both (relF (N+1) (i+1) (m+1) 0) (valF (x+1) 0 (n+1)))

theorem slotAtS (s : Nat → V) (N x i m n : Nat) :
    sat (slotAtF N x i m n) s ↔ SlotAt (s N) (s x) (s i) (s m) (s n) := by
  simp only [slotAtF,SlotAt,exS,andS,relS,valS,push]


end IU4102.Native
