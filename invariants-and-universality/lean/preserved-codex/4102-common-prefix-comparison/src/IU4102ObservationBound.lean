import IU4102StableBit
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

def ReadsSlot (w Z N z₀ i₁ i₂ i₃ k h l m n : V) : Prop :=
  m ∈ w ∧ n ∈ w ∧ ∃ j u, val h l j ∧ CoordinateRead Z N z₀ i₁ i₂ i₃ j k m n u

def readsSlotF (w Z N z₀ i₁ i₂ i₃ k h l m n : Nat) : F :=
  both (.mem m w) (both (.mem n w) (ex (ex (both (valF (h+2) (l+2) 1)
    (coordinateReadF (Z+2) (N+2) (z₀+2) (i₁+2) (i₂+2) (i₃+2) 1 (k+2) (m+2) (n+2) 0)))))

theorem readsSlotS (s : Nat → V) (w Z N z₀ i₁ i₂ i₃ k h l m n : Nat) :
    sat (readsSlotF w Z N z₀ i₁ i₂ i₃ k h l m n) s ↔
      ReadsSlot (s w) (s Z) (s N) (s z₀) (s i₁) (s i₂) (s i₃) (s k) (s h) (s l) (s m) (s n) := by
  simp only [readsSlotF,ReadsSlot,andS,sat,exS,valS,coordinateReadS,push]

def ObservationBound (w I z o Z N z₀ i₁ i₂ i₃ k h b : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ l m n, l ∈ b → ReadsSlot w Z N z₀ i₁ i₂ i₃ k h l m n →
    ∃ r, r ∈ d ∧ PairNumber I z o r m n

def observationBoundF (w I z o Z N z₀ i₁ i₂ i₃ k h b : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.imp (.mem 2 (b+4))
    (.imp (readsSlotF (w+4) (Z+4) (N+4) (z₀+4) (i₁+4) (i₂+4) (i₃+4) (k+4) (h+4) 2 1 0)
      (ex (both (.mem 0 4) (rosterNumberF (I+5) (z+5) (o+5) 0 2 1)))))))))

theorem observationBoundS (s : Nat → V) (w I z o Z N z₀ i₁ i₂ i₃ k h b : Nat) :
    sat (observationBoundF w I z o Z N z₀ i₁ i₂ i₃ k h b) s ↔
      ObservationBound (s w) (s I) (s z) (s o) (s Z) (s N) (s z₀) (s i₁) (s i₂) (s i₃) (s k) (s h) (s b) := by
  simp only [observationBoundF,ObservationBound,exS,andS,sat,readsSlotS,rosterNumberS,push]

theorem observationBound (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃) (k : V) (bw : b ∈ w) (gh : maps h b w) :
    ObservationBound w I z o Z N z₀ i₁ i₂ i₃ k h b := by
  refine stepInduction H hw (ObservationBound w I z o Z N z₀ i₁ i₂ i₃ k h)
    (observationBoundF 1 2 3 4 5 6 7 8 9 10 11 12 0)
    (push w (push I (push z (push o (push Z (push N (push z₀ (push i₁ (push i₂ (push i₃ (push k (fun _ => h))))))))))))
    (by intro; simp only [observationBoundS,push]) ?_ ?_ b bw
  · exact fun i iw zi => ⟨i,iw,fun l _ _ li _ => (zi l li).elim⟩
  rintro i j _ _ ij ⟨d,dw,prev⟩
  by_cases hit : ∃ m n, ReadsSlot w Z N z₀ i₁ i₂ i₃ k h i m n
  · obtain ⟨m,n,mw,nw,t,u,it,co⟩ := hit
    obtain ⟨r,rw,first⟩ := firstNumber H hw num mw nw
    obtain ⟨s,sw,rs⟩ := hw.1.2 r rw
    obtain ⟨l,lw,dl,sl⟩ := jointLength H hw dw sw
    refine ⟨l,lw,?_⟩
    intro a' m' n' aj read
    rcases (ij a').mp aj with ai|rfl
    · obtain ⟨v,vd,vp⟩ := prev _ _ _ ai read
      exact ⟨v,dl _ vd,vp⟩
    obtain ⟨_,_,t',u',it',co'⟩ := read
    have eq := unique gh it' it
    subst t'
    obtain ⟨_,rfl,rfl,_⟩ := obs.plan.unique _ _ _ _ _ _ _ _ _ co co'
    exact ⟨r,sl _ (succMem rs),((first r).mpr rfl).2.1⟩
  refine ⟨d,dw,?_⟩
  intro l m n lj read
  rcases (ij l).mp lj with li|rfl
  · exact prev _ _ _ li read
  exact (hit ⟨m,n,read⟩).elim


end IU4102.Native
