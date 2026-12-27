import IU4102LockCarry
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



def CoordBound (w I z o N i b c : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ m n l, m ∈ c → n ∈ b → CellPosition w I z o N l i m n → l ∈ d

def coordBoundF (w I z o N i b c : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.imp (.mem 2 (c+4)) (.imp (.mem 1 (b+4))
    (.imp (cellPositionF (w+4) (I+4) (z+4) (o+4) (N+4) 0 (i+4) 2 1) (.mem 0 3))))))))

theorem coordBoundS (ρ : Nat → V) (w I z o N i b c : Nat) :
    sat (coordBoundF w I z o N i b c) ρ ↔
      CoordBound (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ i) (ρ b) (ρ c) := by
  simp only [coordBoundF,CoordBound,exS,andS,sat,cellPositionS,push]

theorem ColumnBank.coordBound (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (i : V) (bw : b ∈ w) (cw : c ∈ w) :
    CoordBound w I z o N i b c := by
  refine stepInduction H hw (CoordBound w I z o N i b) (coordBoundF 1 2 3 4 5 6 7 0)
    (push w (push I (push z (push o (push N (push i (fun _ => b))))))) (by intro; simp only [coordBoundS,push]) ?_ ?_ c cw
  · exact fun j jw zj => ⟨j,jw,fun m _ _ mj => (zj m mj).elim⟩
  rintro j t _ _ jt ⟨r,rw,prev⟩
  obtain ⟨s,sw,one⟩ := incidentBound H hw num bank i i j bw
  obtain ⟨d,dw,rd,sd⟩ := jointLength H hw rw sw
  refine ⟨d,dw,?_⟩
  intro m n l mt nb pos
  rcases (jt _).mp mt with mj|rfl
  · exact rd l (prev _ _ _ mj nb pos)
  exact sd l (one _ _ nb (.inl pos))

def CoveredEdge (w I z o N S U i l : V) : Prop :=
  ∃ k m n, succ k i ∧ MarkedTarget S U i m ∧ MarkedTarget S U k n ∧
    CellPosition w I z o N l i m n

def targetSlotF (S U i m : Nat) : F :=
  ex (both (rowF (S+1) (i+1) 0) (relF (U+1) (i+1) 0 (m+1)))

theorem targetSlotS (ρ : Nat → V) (S U i m : Nat) :
    sat (targetSlotF S U i m) ρ ↔ MarkedTarget (ρ S) (ρ U) (ρ i) (ρ m) := by
  simp only [targetSlotF,MarkedTarget,exS,andS,rowS,relS,push]

def coveredEdgeF (w I z o N S U i l : Nat) : F :=
  ex (ex (ex (both (succF 2 (i+3))
      (both (targetSlotF (S+3) (U+3) (i+3) 1)
      (both (targetSlotF (S+3) (U+3) 2 0)
      (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (l+3) (i+3) 1 0))))))

theorem coveredEdgeS (ρ : Nat → V) (w I z o N S U i l : Nat) :
    sat (coveredEdgeF w I z o N S U i l) ρ ↔
      CoveredEdge (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ S) (ρ U) (ρ i) (ρ l) := by
  simp only [coveredEdgeF,CoveredEdge,exS,andS,succS,targetSlotS,cellPositionS,push]


theorem MarkBank.edgeLength (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (marks : MarkBank w a L W S) (act : TreeAction w a L W U) (i : V) :
    ∃ d, d ∈ w ∧ ∀ l, CoveredEdge w I z o N S U i l → l ∈ d := by
  by_cases ex' : ∃ l, CoveredEdge w I z o N S U i l
  · obtain ⟨l,k,m,n,ki,⟨x,_,xm⟩,⟨y,_,yn⟩,_⟩ := ex'
    obtain ⟨b,bw,fb⟩ := marks.freeAfter H trees act (act.types yn).1
    obtain ⟨c,cw,fc⟩ := marks.freeAfter H trees act (act.types xm).1
    obtain ⟨d,dw,bound⟩ := bank.coordBound H trees.nats num i bw cw
    refine ⟨d,dw,?_⟩
    rintro l' ⟨k',m',n',ki',sm,sn,pos⟩
    cases predEq H ki ki'
    exact bound _ _ _ (Classical.byContradiction fun mc => fc _ mc sm)
      (Classical.byContradiction fun nb => fb _ nb sn) pos
  obtain ⟨d,dw,_⟩ := trees.nats.1.1
  exact ⟨d,dw,fun l h => (ex' ⟨l,h⟩).elim⟩


end IU4102.Native
