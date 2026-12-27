import IU4102ReachSections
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



def SlotBound (w I z o N k : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ j i m n, j ∈ k → CellPosition w I z o N j i m n → m ∈ d ∧ n ∈ d

def slotBoundF (w I z o N k : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.all (.imp (.mem 3 (k+5))
    (.imp (cellPositionF (w+5) (I+5) (z+5) (o+5) (N+5) 3 2 1 0) (both (.mem 1 4) (.mem 0 4)))))))))

theorem slotBoundS (s : Nat → V) (w I z o N k : Nat) :
    sat (slotBoundF w I z o N k) s ↔
      SlotBound (s w) (s I) (s z) (s o) (s N) (s k) := by
  simp only [slotBoundF,SlotBound,exS,andS,sat,cellPositionS,push]

theorem slotBound (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (kw : k ∈ w) : SlotBound w I z o N k := by
  refine stepInduction H hw (SlotBound w I z o N) (slotBoundF 1 2 3 4 5 0)
    (push w (push I (push z (push o (fun _ => N))))) (by intro; simp only [slotBoundS,push]) ?_ ?_ k kw
  · exact fun i iw zi => ⟨i,iw,fun j _ _ _ ji => (zi j ji).elim⟩
  rintro i j _ _ ij ⟨d,dw,bd⟩
  by_cases occ : Occupied w I z o N i
  · obtain ⟨r,m,n,pos⟩ := occ
    obtain ⟨_,_,mw,nw⟩ := pos.extent bank
    obtain ⟨s,sw,ms⟩ := hw.1.2 m mw
    obtain ⟨t,tw,nt⟩ := hw.1.2 n nw
    obtain ⟨l,lw,sl,tl⟩ := jointLength H hw sw tw
    obtain ⟨b,bw,db,lb⟩ := jointLength H hw dw lw
    refine ⟨b,bw,?_⟩
    intro v r' m' n' vj pos'
    rcases (ij v).mp vj with vi|rfl
    · have pair' := bd v r' m' n' vi pos'
      exact ⟨db m' pair'.1,db n' pair'.2⟩
    obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
    exact ⟨lb m (sl m (succMem ms)),lb n (tl n (succMem nt))⟩
  refine ⟨d,dw,?_⟩
  intro v r m n vj pos
  rcases (ij v).mp vj with vi|rfl
  · exact bd v r m n vi pos
  exact (occ ⟨r,m,n,pos⟩).elim

theorem CellPosition.address (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N)
    (left : CellPosition w I z o N l i m n) (right' : CellPosition w I z o N r i m n) :
    l = r := by
  obtain ⟨nw,b,mb,bl⟩ := left
  obtain ⟨_,c,mc,cr⟩ := right'
  cases bank.single mb mc
  obtain ⟨_,_,key⟩ := firstNumber H hw num (bank.typeOf mb).2.2 nw
  exact ((key l).mp bl).trans ((key r).mp cr).symm

def IncidentSlot (w I z o N i j m n l : V) : Prop :=
  CellPosition w I z o N l i m n ∨ CellPosition w I z o N l j n m

def incidentSlotF (w I z o N i j m n l : Nat) : F :=
  alt (cellPositionF w I z o N l i m n) (cellPositionF w I z o N l j n m)

theorem incidentSlotS (s : Nat → V) (w I z o N i j m n l : Nat) :
    sat (incidentSlotF w I z o N i j m n l) s ↔
      IncidentSlot (s w) (s I) (s z) (s o) (s N) (s i) (s j) (s m) (s n) (s l) := by
  simp only [incidentSlotF,IncidentSlot,orS,cellPositionS]

def IncidentBound (w I z o N i j m d : V) : Prop :=
  ∃ b, b ∈ w ∧ ∀ n l, n ∈ d → IncidentSlot w I z o N i j m n l → l ∈ b

def incidentBoundF (w I z o N i j m d : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.imp (.mem 1 (d+3))
    (.imp (incidentSlotF (w+3) (I+3) (z+3) (o+3) (N+3) (i+3) (j+3) (m+3) 1 0) (.mem 0 2))))))

theorem incidentBoundS (s : Nat → V) (w I z o N i j m d : Nat) :
    sat (incidentBoundF w I z o N i j m d) s ↔
      IncidentBound (s w) (s I) (s z) (s o) (s N) (s i) (s j) (s m) (s d) := by
  simp only [incidentBoundF,IncidentBound,exS,andS,sat,incidentSlotS,push]

theorem incidentBound (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (i j m : V) (dw : d ∈ w) :
    IncidentBound w I z o N i j m d := by
  refine stepInduction H hw (IncidentBound w I z o N i j m) (incidentBoundF 1 2 3 4 5 6 7 8 0)
    (push w (push I (push z (push o (push N (push i (push j (fun _ => m)))))))) (by intro; simp only [incidentBoundS,push]) ?_ ?_ d dw
  · exact fun s sw zs => ⟨s,sw,fun n _ ns => (zs n ns).elim⟩
  rintro s t _ _ st ⟨b,bw,bd⟩
  have one (i m n : V) : ∃ u, u ∈ w ∧ ∀ l, CellPosition w I z o N l i m n → l ∈ u := by
    by_cases ex' : ∃ l, CellPosition w I z o N l i m n
    · obtain ⟨l,pos⟩ := ex'
      obtain ⟨u,uw,lu⟩ := hw.1.2 l (pos.extent bank).1
      exact ⟨u,uw,fun _ h' => pos.address H hw num bank h' ▸ succMem lu⟩
    exact ⟨b,bw,fun l h' => (ex' ⟨l,h'⟩).elim⟩
  obtain ⟨u,uw,one'⟩ := one i m s
  obtain ⟨v,vw,two'⟩ := one j s m
  obtain ⟨l,lw,ul,vl⟩ := jointLength H hw uw vw
  obtain ⟨r,rw,br,lr⟩ := jointLength H hw bw lw
  refine ⟨r,rw,?_⟩
  intro n x nt pos
  rcases (st n).mp nt with ns|rfl
  · exact br x (bd n x ns pos)
  exact lr x (pos.elim (fun p' => ul x (one' x p')) (fun p' => vl x (two' x p')) )


end IU4102.Native
