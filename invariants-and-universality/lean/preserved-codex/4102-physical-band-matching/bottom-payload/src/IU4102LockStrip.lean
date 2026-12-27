import IU4102LockObserver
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



def BottomStrip (w I z o N k b j : V) : Prop :=
  ∃ m n, m ∈ b ∧ CellPosition w I z o N j k m n

def stripF (w I z o N k b j : Nat) : F :=
  ex (ex (both (.mem 1 (b+2)) (cellPositionF (w+2) (I+2) (z+2) (o+2) (N+2) (j+2) (k+2) 1 0)))

theorem stripS (ρ : Nat → V) (w I z o N k b j : Nat) :
    sat (stripF w I z o N k b j) ρ ↔ BottomStrip (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ b) (ρ j) := by
  simp only [stripF,BottomStrip,sat,exS,andS,cellPositionS,push]

theorem ColumnBank.strip (H : ZF V) (bank : ColumnBank w a I z o e N) (k b : V) :
    ∃ M : V, ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j := by
  obtain ⟨M,get⟩ := sep H w (BottomStrip w I z o N k b) (stripF 1 2 3 4 5 6 7 0)
    (push w (push I (push z (push o (push N (push k fun _ => b))))))
    (by intro; simp only [stripS,push])
  exact ⟨M,fun j => (get j).trans <| and_iff_right_of_imp
    (fun ⟨_,_,_,pos⟩ => (pos.extent bank).1)⟩

def CopyStrip (w I z o N k b h x y t : V) : Prop :=
  maps t w w ∧ (∀ j, ¬ BottomStrip w I z o N k b j → ∀ v, val t j v ↔ val y j v) ∧
    ∀ l m n j d v, l ∈ b → val h l m →
      CellPosition w I z o N j k l n → CellPosition w I z o N d k m n →
      (val t j v ↔ val x d v)

def copyStripF (w I z o N k b h x y t : Nat) : F :=
  both (mapsF t w w) (both
    (.all (.imp (.imp (stripF (w+1) (I+1) (z+1) (o+1) (N+1) (k+1) (b+1) 0) .bot)
      (.all (iffF (valF (t+2) 1 0) (valF (y+2) 1 0)))))
    (.all (.all (.all (.all (.all (.all
      (.imp (.mem 5 (b+6)) (.imp (valF (h+6) 5 4)
        (.imp (cellPositionF (w+6) (I+6) (z+6) (o+6) (N+6) 2 (k+6) 5 3)
          (.imp (cellPositionF (w+6) (I+6) (z+6) (o+6) (N+6) 1 (k+6) 4 3)
            (iffF (valF (t+6) 2 0) (valF (x+6) 1 0)))))))))))))

theorem copyStripS (ρ : Nat → V) (w I z o N k b h x y t : Nat) :
    sat (copyStripF w I z o N k b h x y t) ρ ↔
      CopyStrip (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ b) (ρ h) (ρ x) (ρ y) (ρ t) := by
  simp only [copyStripF,CopyStrip,mapsS,andS,sat,stripS,cellPositionS,valS,iffS,Not,push]

def SendsPrefix (U k h : V) : Prop :=
  ∀ l m, val h l m → rel U k m l

theorem LiftGraph.stripRead (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k)
    (act : TreeAction w a L W U) (send : SendsPrefix U k h)
    (lift' : LiftGraph w I z o N L W U g) (xr : val g x r)
    (lh : val h l m) (jl : CellPosition w I z o N j k l n)
    (dm : CellPosition w I z o N d k m n) (v : V) :
    val r j v ↔ val x d v := by
  have hw := trees.nats
  obtain ⟨c,lc⟩ := bank.slot (trees.height.1 i ia k (succMem ki)) (jl.extent bank).2.2.1
  obtain ⟨e,me⟩ := bank.slot (dm.extent bank).2.1 (dm.extent bank).2.2.1
  obtain ⟨gx,mv⟩ := (lift'.read _ _).mp xr
  obtain ⟨q,gq,read⟩ := trialStream H hw num gx (bank.typeOf me).2.2
  have tr := (read q).mpr rfl
  have src : TransportedColumn w I z o N L W U x k l q :=
    ⟨m,e,q,send l m lh,me,tr,gq,.inl ⟨zk,rfl⟩⟩
  have out := mv.readColumn H num bank act trees gx lc src
  exact (jl.digit H hw num bank lc r v).symm.trans
    ((and_iff_right (show n ∈ w from jl.1)).symm.trans (((out.2 n v).symm).trans
      ((tr.2 n v).trans ((and_iff_right dm.1).trans (dm.digit H hw num bank me x v)))))


end IU4102.Native
