import IU4102MatchTape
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


def Mirrors (U R : V) : Prop := ∀ i m n, rel R i m n ↔ rel U i n m

def TapeCluster (w a L W N x y : V) : Prop :=
  ∀ d, d ∈ w → ∃ U R p q, TreeAction w a L W U ∧ Mirrors U R ∧
    Tape w N U p ∧ Tape w N R q ∧ SameWord p x d ∧ SameWord q y d

theorem twoDigits (H : ZF V) (hw : omega w) (bw : b ∈ w) (cw : c ∈ w) :
    ∃ d, d ∈ w ∧ b ∈ d ∧ c ∈ d := by
  obtain ⟨s,sw,bs⟩ := hw.1.2 _ bw
  obtain ⟨t,tw,ct⟩ := hw.1.2 _ cw
  obtain ⟨d,dw,sd,td⟩ := jointLength H hw sw tw
  exact ⟨d,dw,sd _ (succMem bs),td _ (succMem ct)⟩

theorem SlotAt.functional (bank : ColumnBank w a I z o e N) (gx : maps x w w)
    (mn : SlotAt N x i m n) (ml : SlotAt N x i m l) : n = l := by
  obtain ⟨b,mb,bn⟩ := mn
  obtain ⟨c,mc,cl⟩ := ml
  cases bank.single mb mc
  exact unique gx bn cl

theorem TapeCluster.joint (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (cl : TapeCluster w a L W N x y)
    (mn : SlotAt N x i m n) (kl : SlotAt N x j k l) :
    ∃ U, TreeAction w a L W U ∧ rel U i m n ∧ rel U j k l := by
  obtain ⟨b,mb,bn⟩ := mn
  obtain ⟨c,kc,cl'⟩ := kl
  obtain ⟨d,dw,bd,cd⟩ := twoDigits H hw (bank.typeOf mb).2.2 (bank.typeOf kc).2.2
  obtain ⟨U,_,_,_,act,_,tape,_,same,_⟩ := cl d dw
  exact ⟨U,act,(tape.slot num bank mb).mp ((same _ _ bd).mpr bn),
    (tape.slot num bank kc).mp ((same _ _ cd).mpr cl')⟩

theorem TapeCluster.onto (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gy : maps y w w) (cl : TapeCluster w a L W N x y) (ia : i ∈ a) (nw : n ∈ w) :
    ∃ m, SlotAt N x i m n := by
  obtain ⟨b,nb⟩ := bank.slot ia nw
  obtain ⟨m,bm⟩ := total gy (bank.typeOf nb).2.2
  obtain ⟨c,mc⟩ := bank.slot ia (typed gy bm).2
  obtain ⟨d,dw,bd,cd⟩ := twoDigits H hw (bank.typeOf nb).2.2 (bank.typeOf mc).2.2
  obtain ⟨_,_,_,_,_,rev,fwd,back,ax,by'⟩ := cl d dw
  exact ⟨m,c,mc,(ax _ _ cd).mp ((fwd.slot num bank mc).mpr
    ((rev _ _ _).mp ((back.slot num bank nb).mp ((by' _ _ bd).mpr bm))))⟩

def TapeRow (w N x i f : V) : Prop :=
  maps f w w ∧ ∀ m n, val f m n ↔ SlotAt N x i m n

def tapeRowF (w N x i f : Nat) : F :=
  both (mapsF f w w) (.all (.all (iffF (valF (f+2) 1 0) (slotAtF (N+2) (x+2) (i+2) 1 0))))

theorem tapeRowS (s : Nat → V) (w N x i f : Nat) :
    sat (tapeRowF w N x i f) s ↔ TapeRow (s w) (s N) (s x) (s i) (s f) := by
  simp only [tapeRowF,TapeRow,andS,mapsS,sat,iffS,valS,slotAtS,push]


end IU4102.Native
