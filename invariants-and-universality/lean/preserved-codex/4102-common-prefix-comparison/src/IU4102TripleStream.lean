import IU4102SupplyDigit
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

def ColumnRequest (k D₀ D₁ D₂ h₀ h₁ f b n u : V) : Prop :=
  (∃ v, TripleDatum k D₀ D₁ D₂ h₀ h₁ f b v ∧ SupplyDigit k v n u) ∨
    ((¬ ∃ v, TripleDatum k D₀ D₁ D₂ h₀ h₁ f b v) ∧ void u)

def columnRequestF (k D₀ D₁ D₂ h₀ h₁ f b n u : Nat) : F :=
  alt (ex (both (tripleDatumF (k+1) (D₀+1) (D₁+1) (D₂+1) (h₀+1) (h₁+1) (f+1) (b+1) 0)
    (supplyDigitF (k+1) 0 (n+1) (u+1))))
    (both (.imp (ex (tripleDatumF (k+1) (D₀+1) (D₁+1) (D₂+1) (h₀+1) (h₁+1) (f+1) (b+1) 0)) .bot) (voidF u))

theorem columnRequestS (s : Nat → V) (k D₀ D₁ D₂ h₀ h₁ f b n u : Nat) :
    sat (columnRequestF k D₀ D₁ D₂ h₀ h₁ f b n u) s ↔
      ColumnRequest (s k) (s D₀) (s D₁) (s D₂) (s h₀) (s h₁) (s f) (s b) (s n) (s u) := by
  simp only [columnRequestF,ColumnRequest,orS,exS,andS,tripleDatumS,supplyDigitS,sat,Not,voidS,push]

def StreamRequest (I z o k D₀ D₁ D₂ h₀ h₁ f j u : V) : Prop :=
  ∀ b n, PairNumber I z o j b n → ColumnRequest k D₀ D₁ D₂ h₀ h₁ f b n u

def streamRequestF (I z o k D₀ D₁ D₂ h₀ h₁ f j u : Nat) : F :=
  .all (.all (.imp (rosterNumberF (I+2) (z+2) (o+2) (j+2) 1 0)
    (columnRequestF (k+2) (D₀+2) (D₁+2) (D₂+2) (h₀+2) (h₁+2) (f+2) 1 0 (u+2))))

theorem streamRequestS (s : Nat → V) (I z o k D₀ D₁ D₂ h₀ h₁ f j u : Nat) :
    sat (streamRequestF I z o k D₀ D₁ D₂ h₀ h₁ f j u) s ↔
      StreamRequest (s I) (s z) (s o) (s k) (s D₀) (s D₁) (s D₂) (s h₀) (s h₁) (s f) (s j) (s u) := by
  simp only [streamRequestF,StreamRequest,sat,rosterNumberS,columnRequestS,push]

theorem ThreeCharts.request (H : ZF V) (hw : omega w)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂) 
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) (b : V) (nw : n ∈ w) :
    ∃ u, u ∈ w ∧ ∀ r, ColumnRequest k D₀ D₁ D₂ h₀ h₁ f b n r ↔ r = u := by
  by_cases ha' : ∃ v, TripleDatum k D₀ D₁ D₂ h₀ h₁ f b v
  · obtain ⟨v,dv⟩ := ha'
    obtain ⟨ty,single⟩ := ch.functional seed b
    obtain ⟨u,uw,read⟩ := supplyDigit H hw (ty _ dv) nw
    refine ⟨u,uw,fun r => ⟨?_,fun e' => .inl ⟨v,dv,(read r).mpr e'⟩⟩⟩
    rintro (⟨v',dv',digit⟩|⟨ne,_⟩)
    · exact (read r).mp ((single v' v dv' dv) ▸ digit)
    exact (ne ⟨v,dv⟩).elim
  obtain ⟨u,uw,zu⟩ := hw.1.1
  refine ⟨u,uw,fun r => ⟨?_,fun e' => .inr ⟨ha',e'.symm ▸ zu⟩⟩⟩
  rintro (⟨v,dv,_⟩|⟨_,zr⟩)
  · exact (ha' ⟨v,dv⟩).elim
  exact emptyEq H zr zu

theorem ThreeCharts.stream (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) :
    ∃ x, maps x w w ∧ ∀ b v, b ∈ w → TripleDatum k D₀ D₁ D₂ h₀ h₁ f b v →
      TrialCell w I z o x k b v := by
  have req (l : V) (lw : l ∈ w) :
      ∃ u, u ∈ w ∧ ∀ r, StreamRequest I z o k D₀ D₁ D₂ h₀ h₁ f l r ↔ r = u := by
    obtain ⟨b,n,_,nw,key⟩ := num.decode l lw
    obtain ⟨u,uw,read⟩ := ch.request H hw seed b nw
    refine ⟨u,uw,fun r => ⟨fun test => (read r).mp (test b n key),?_⟩⟩
    intro ru b' n' key'
    obtain ⟨rfl,rfl⟩ := num.unique l b n b' n' key key'
    exact (read r).mpr ru
  obtain ⟨x,gx,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (StreamRequest I z o k D₀ D₁ D₂ h₀ h₁ f) (streamRequestF 2 3 4 5 6 7 8 9 10 11 1 0)
    (push I (push z (push o (push k (push D₀ (push D₁ (push D₂ (push h₀ (push h₁ (fun _ => f)))))))))) (by intros; simp only [streamRequestS,push]) req
  refine ⟨x,gx,?_⟩
  intro b v bw dv
  obtain ⟨shape,single⟩ := ch.functional seed b
  apply suppliedCell H hw (shape v dv)
  intro n u nw
  constructor
  · rintro ⟨l,key,lu⟩
    rcases ((read l u).mp lu).2 b n key.2.1 with ⟨v',dv',sup⟩|⟨ne,_⟩
    · exact (single v' v dv' dv) ▸ sup
    exact (ne ⟨v,dv⟩).elim
  intro digit
  obtain ⟨l,lw,test⟩ := firstNumber H hw num bw nw
  have key := (test l).mpr rfl
  refine ⟨l,key,(read l u).mpr ⟨lw,?_⟩⟩
  intro b' n' key'
  obtain ⟨rfl,rfl⟩ := num.unique l b n b' n' key.2.1 key'
  exact .inl ⟨v,dv,digit⟩


end IU4102.Native
