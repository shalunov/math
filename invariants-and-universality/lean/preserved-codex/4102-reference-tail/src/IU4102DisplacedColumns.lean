import IU4102ShiftAction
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


def DigitBound (w I z o N a L W k : V) : Prop :=
  ∃ b, b ∈ w ∧ ∀ j i m n d, j ∈ k → CellPosition w I z o N j i m n → FreeSlot a L W i m d → d ∈ b

def digitBoundF (w I z o N a L W k : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.all (.all (.imp (.mem 4 (k+6))
    (.imp (cellPositionF (w+6) (I+6) (z+6) (o+6) (N+6) 4 3 2 1)
      (.imp (freeSlotF (a+6) (L+6) (W+6) 3 2 0) (.mem 0 5))))))))))

theorem digitBoundS (s : Nat → V) (w I z o N a L W k : Nat) :
    sat (digitBoundF w I z o N a L W k) s ↔
      DigitBound (s w) (s I) (s z) (s o) (s N) (s a) (s L) (s W) (s k) := by
  simp only [digitBoundF,DigitBound,exS,andS,sat,cellPositionS,freeSlotS,push]

theorem digitBound (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (trees : AddressTrees w a L W) (kw : k ∈ w) :
    DigitBound w I z o N a L W k := by
  have hw := trees.nats
  refine stepInduction H hw (DigitBound w I z o N a L W)
    (digitBoundF 1 2 3 4 5 6 7 8 0) (push w (push I (push z (push o (push N (push a (push L (fun _ => W))))))))
    (by intro; simp only [digitBoundS,push]) ?_ ?_ k kw
  · exact fun i iw zi => ⟨i,iw,fun j _ _ _ _ ji => (zi j ji).elim⟩
  rintro i j _ _ ij ⟨b,bw,bound⟩
  by_cases occ : Occupied w I z o N i
  · obtain ⟨r,m,n,pos⟩ := occ
    obtain ⟨d,dw,md⟩ := trees.digit (i := r) (pos.extent bank).2.2.1
    obtain ⟨s,sw,ds⟩ := hw.1.2 d dw
    obtain ⟨l,lw,bl,sl⟩ := jointLength H hw bw sw
    refine ⟨l,lw,?_⟩
    intro v r' m' n' t vj pos' mt
    rcases (ij v).mp vj with vi|rfl
    · exact bl t (bound v r' m' n' t vi pos' mt)
    obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
    exact (trees.digitEq md mt) ▸ sl d (succMem ds)
  refine ⟨b,bw,?_⟩
  intro v r m n t vj pos mt
  rcases (ij v).mp vj with vi|rfl
  · exact bound v r m n t vi pos mt
  exact (occ ⟨r,m,n,pos⟩).elim

def Displaced (w I z o N k U : V) : Prop :=
  ∀ i m l j n r s, rel U i m l → CellPosition w I z o N j i m n →
    CellPosition w I z o N r i l s → r ∈ k → j ∉ k

theorem displacedAction (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (trees : AddressTrees w a L W) (kw : k ∈ w) :
    ∃ U, TreeAction w a L W U ∧ Displaced w I z o N k U := by
  obtain ⟨b,bw,bd⟩ := digitBound H num bank trees kw
  obtain ⟨f,pf,far⟩ := movesPast H trees.nats bw b bw
  obtain ⟨U,act,read⟩ := trees.shiftAction H pf
  refine ⟨U,act,?_⟩
  intro i m l j n r s ml pos pos' rk jk
  obtain ⟨d,_,md⟩ := trees.digit (i := i) (act.types ml).2.1
  obtain ⟨e',_,le'⟩ := trees.digit (i := i) (act.types ml).2.2
  exact far d e' (read i m l d e' ml md le') (bd j i m n d jk pos md) (bd r i l s e' rk pos' le')

theorem Displaced.stable (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (far : Displaced w I z o N k U)
    (gx : maps x w w) (gx' : maps x₀ w w)
    (mv : CodeMotion w I z o N L W U x y) (mv' : CodeMotion w I z o N L W U x₀ y₀)
    (away : ∀ j, j ∉ k → ∀ t, val x j t ↔ val x₀ j t)
    (rk : r ∈ k) (occ : Occupied w I z o N r) (t : V) : val y r t ↔ val y₀ r t := by
  obtain ⟨i,l,s,pos⟩ := occ
  obtain ⟨_,ia,lw,sw⟩ := pos.extent bank
  have hw := trees.nats
  obtain ⟨m,ml⟩ := per.ontoAt ia lw
  obtain ⟨b,mb⟩ := bank.slot ia (per.types ml).2.1
  obtain ⟨d,ld⟩ := bank.slot ia lw
  obtain ⟨f,gf,ef⟩ := trialStream H hw num gx (bank.typeOf mb).2.2
  have sp := (ef f).mpr rfl
  have sp' : TrialStream w I z o x₀ b f := by
    refine ⟨gf,?_⟩
    intro n v
    rw [sp.2]
    apply and_congr_right
    intro nw
    obtain ⟨j,js⟩ := bank.position H hw num ia (per.types ml).2.1 nw
    exact (js.digit H hw num bank mb x v).trans
      ((away j (far i m l j n r s ml js pos rk) v).trans (js.digit H hw num bank mb x₀ v).symm)
  obtain ⟨q,_,eq⟩ := per.streamMotion H trees ia gf
  have step := (eq q).mpr rfl
  have l₀ := mv.readColumn H num bank per trees gx ld ⟨m,b,f,ml,mb,sp,step⟩
  have l₁ := mv'.readColumn H num bank per trees gx' ld ⟨m,b,f,ml,mb,sp',step⟩
  exact (pos.digit H hw num bank ld y t).symm.trans (((and_iff_right sw).symm.trans (l₀.2 s t).symm).trans
    ((l₁.2 s t).trans ((and_iff_right sw).trans (pos.digit H hw num bank ld y₀ t))))

end IU4102.Native
