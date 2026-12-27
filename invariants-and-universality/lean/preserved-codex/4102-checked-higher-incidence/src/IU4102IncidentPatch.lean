import IU4102IncidentCoordinates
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



def ToWrite (w I z o N i j m d h g l v : V) : Prop :=
  ∃ n, n ∈ d ∧ ((CellPosition w I z o N l i m n ∧ val h n v) ∨
    (CellPosition w I z o N l j n m ∧ val g n v))

def toWriteF (w I z o N i j m d h g l v : Nat) : F :=
  ex (both (.mem 0 (d+1))
    (alt (both (cellPositionF (w+1) (I+1) (z+1) (o+1) (N+1) (l+1) (i+1) (m+1) 0) (valF (h+1) 0 (v+1)))
      (both (cellPositionF (w+1) (I+1) (z+1) (o+1) (N+1) (l+1) (j+1) 0 (m+1)) (valF (g+1) 0 (v+1)))) )

theorem toWriteS (s : Nat → V) (w I z o N i j m d h g l v : Nat) :
    sat (toWriteF w I z o N i j m d h g l v) s ↔
      ToWrite (s w) (s I) (s z) (s o) (s N) (s i) (s j) (s m) (s d) (s h) (s g) (s l) (s v) := by
  simp only [toWriteF,ToWrite,exS,andS,sat,orS,cellPositionS,valS,push]

def Written (w I z o N i j m d h g x : V) : Prop :=
  ∀ l v, ToWrite w I z o N i j m d h g l v → val x l v

def writtenF (w I z o N i j m d h g x : Nat) : F :=
  .all (.all (.imp (toWriteF (w+2) (I+2) (z+2) (o+2) (N+2) (i+2) (j+2) (m+2) (d+2) (h+2) (g+2) 1 0)
    (valF (x+2) 1 0)))

theorem writtenS (s : Nat → V) (w I z o N i j m d h g x : Nat) :
    sat (writtenF w I z o N i j m d h g x) s ↔
      Written (s w) (s I) (s z) (s o) (s N) (s i) (s j) (s m) (s d) (s h) (s g) (s x) := by
  simp only [writtenF,Written,sat,toWriteS,valS,push]

theorem ToWrite.single (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ne : i ≠ j) (gh : maps h d w) (gg : maps g d w)
    (l' : ToWrite w I z o N i j m d h g l u) (r' : ToWrite w I z o N i j m d h g l v) : u = v := by
  obtain ⟨n,_,⟨p',e'⟩|⟨p',e'⟩⟩ := l' <;> obtain ⟨n',_,⟨q',f'⟩|⟨q',f'⟩⟩ := r'
  · cases (p'.fixed num bank q').2.2
    exact unique gh e' f'
  · exact (ne (p'.fixed num bank q').1).elim
  · exact (ne (q'.fixed num bank p').1).elim
  cases (p'.fixed num bank q').2.1
  exact unique gg e' f'

theorem Written.openAt (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (dw : d ∈ w) (wr : Written w I z o N i j m d h g x) :
    ∃ l, l ∈ w ∧ ∀ y, SameWord x y l → Written w I z o N i j m d h g y := by
  obtain ⟨b,bw,bd⟩ := incidentBound H hw num bank i j m dw
  refine ⟨b,bw,?_⟩
  intro y eq l v key
  have xv := wr l v key
  obtain ⟨n,nd,alt'⟩ := key
  have slot : IncidentSlot w I z o N i j m n l :=
    alt'.elim (fun a' => .inl a'.1) (fun a' => .inr a'.1)
  exact (eq l v (bd n l nd slot)).mp xv

def InstallDigit (w I z o N i j m d h g x l v : V) : Prop :=
  ToWrite w I z o N i j m d h g l v ∨
    ((¬ ∃ u, ToWrite w I z o N i j m d h g l u) ∧ val x l v)

def installDigitF (w I z o N i j m d h g x l v : Nat) : F :=
  alt (toWriteF w I z o N i j m d h g l v)
    (both (.imp (ex (toWriteF (w+1) (I+1) (z+1) (o+1) (N+1) (i+1) (j+1) (m+1)
      (d+1) (h+1) (g+1) (l+1) 0)) .bot) (valF x l v))

theorem installDigitS (s : Nat → V) (w I z o N i j m d h g x l v : Nat) :
    sat (installDigitF w I z o N i j m d h g x l v) s ↔
      InstallDigit (s w) (s I) (s z) (s o) (s N) (s i) (s j) (s m) (s d) (s h) (s g) (s x) (s l) (s v) := by
  simp only [installDigitF,InstallDigit,orS,toWriteS,andS,sat,Not,exS,valS,push]

theorem writeFresh (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ne : i ≠ j) (gh : maps h d w) (gg : maps g d w) (gx : maps x w w)
    (fresh : ∀ l n, l ∈ k → ¬ IncidentSlot w I z o N i j m n l) :
    ∃ y, maps y w w ∧ SameWord x y k ∧ Written w I z o N i j m d h g y := by
  obtain ⟨y,gy,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (InstallDigit w I z o N i j m d h g x) (installDigitF 2 3 4 5 6 7 8 9 10 11 12 13 1 0)
    (push w (push I (push z (push o (push N (push i (push j (push m (push d (push h (push g (fun _ => x)))))))))))) (by intros; simp only [installDigitS,push]) (by
      intro l lw
      by_cases hit : ∃ v, ToWrite w I z o N i j m d h g l v
      · obtain ⟨v,wr⟩ := hit
        have vw : v ∈ w := by
          obtain ⟨_,_,⟨_,hv⟩|⟨_,gv⟩⟩ := wr
          · exact (typed gh hv).2
          exact (typed gg gv).2
        exact ⟨v,vw,fun u => ⟨fun h' => (h'.resolve_right (fun no => no.1 ⟨v,wr⟩)).single num bank ne gh gg wr,
          fun eq => .inl (eq.symm ▸ wr)⟩⟩
      obtain ⟨v,lv⟩ := total gx lw
      exact ⟨v,(typed gx lv).2,fun u => ⟨fun h' => unique gx (h'.resolve_left (fun hu => hit ⟨u,hu⟩)).2 lv,
        fun eq => .inr ⟨hit,eq.symm ▸ lv⟩⟩⟩)
  refine ⟨y,gy,?_,?_⟩
  · intro l v lk
    have no : ¬ ∃ u, ToWrite w I z o N i j m d h g l u := by
      rintro ⟨_,n,_,key⟩
      exact fresh l n lk (key.elim (fun a' => .inl a'.1) (fun a' => .inr a'.1))
    exact ⟨fun lv => (read l v).mpr ⟨(typed gx lv).1,.inr ⟨no,lv⟩⟩,
      fun ly => (((read l v).mp ly).2.resolve_left (fun h' => no ⟨v,h'⟩)).2⟩
  intro l v key
  refine (read l v).mpr ⟨?_,.inl key⟩
  obtain ⟨_,_,⟨pos,_⟩|⟨pos,_⟩⟩ := key <;> exact (pos.extent bank).1

end IU4102.Native
