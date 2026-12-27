import IU4102LockEdges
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



def EdgeCover (w I z o N e S U b d : V) : Prop :=
  ∀ i r l, r ∈ b → val e i r → CoveredEdge w I z o N S U i l → l ∈ d

def edgeDepthF (w I z o N e S U b : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.imp (.mem 1 (b+4)) (.imp (valF (e+4) 2 1)
    (.imp (coveredEdgeF (w+4) (I+4) (z+4) (o+4) (N+4) (S+4) (U+4) 2 0) (.mem 0 3))))))))

theorem edgeDepthS (ρ : Nat → V) (w I z o N e S U b : Nat) :
    sat (edgeDepthF w I z o N e S U b) ρ ↔
      ∃ d, d ∈ ρ w ∧ EdgeCover (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ e) (ρ S) (ρ U) (ρ b) d := by
  simp only [edgeDepthF,EdgeCover,sat,andS,exS,coveredEdgeS,valS,push]

theorem MarkBank.edges (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (marks : MarkBank w a L W S) (act : TreeAction w a L W U) (bw : b ∈ w) :
    ∃ d, d ∈ w ∧ EdgeCover w I z o N e S U b d := by
  refine stepInduction H trees.nats (fun b => ∃ d, d ∈ w ∧ EdgeCover w I z o N e S U b d)
    (edgeDepthF 1 2 3 4 5 6 7 8 0) (push w (push I (push z (push o (push N (push e (push S (fun _ => U))))))))
    (by intro; simp only [edgeDepthS,push]) ?_ ?_ b bw
  · exact fun j jw zj => ⟨j,jw,fun _ r _ rj => (zj r rj).elim⟩
  rintro j t _ _ jt ⟨d,dw,prev⟩
  by_cases has : ∃ i, val e i j
  · obtain ⟨i,ij⟩ := has
    obtain ⟨l,lw,last⟩ := marks.edgeLength H trees num bank act i
    obtain ⟨m,mw,dm,lm⟩ := jointLength H trees.nats dw lw
    refine ⟨m,mw,?_⟩
    intro i' r p rt ir edge
    rcases (jt r).mp rt with rj|rfl
    · exact dm p (prev _ _ _ rj ir edge)
    cases bank.inject _ _ _ ir ij
    exact lm p (last p edge)
  exact ⟨d,dw,fun i r p rt ir => prev i r p (((jt _).mp rt).resolve_right
    (fun eq => has ⟨i,eq ▸ ir⟩)) ir⟩

def MarkedLinks (e S U b D Z : V) : Prop :=
  ∀ i k r m n x y, succ k i → val e i r → r ∈ b → row S i m → row S k n →
    rel U i m x → rel U k n y → (LinkBit D i m n ↔ LinkBit Z i x y)

theorem EdgeCover.links (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (move : DiagramMove w a L W U D Y) (target : RawAddressData w a Z)
    (near : Near w I z o N l Y Z) (cover : EdgeCover w I z o N e S U b d) (dl : sub d l) :
    MarkedLinks e S U b D Z := by
  intro i k r m n x y ki ir rb sm sn mx ny
  obtain ⟨j,pos⟩ := bank.position H hw num (move.per.types mx).1
    (move.per.types mx).2.2 (move.per.types ny).2.2
  have jl := dl j (cover i r j rb ir ⟨k,x,y,ki,⟨_,sm,mx⟩,⟨_,sn,ny⟩,pos⟩)
  exact (move.link H ki mx ny).trans (near.keepsLink move.target target bank ki jl pos)


end IU4102.Native
