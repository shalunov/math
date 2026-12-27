import IU4102CaptureSeed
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

def RowDepth (w I z o h d : V) : Prop :=
  ∃ r, r ∈ w ∧ ∀ j m n b l, j ∈ d → PairNumber I z o j m n →
    val h m b → FirstNumber w I z o b n l → l ∈ r

def rowDepthF (w I z o h d : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.all (.all (.all (.imp (.mem 4 (d+6))
    (.imp (rosterNumberF (I+6) (z+6) (o+6) 4 3 2) (.imp (valF (h+6) 3 1)
     (.imp (firstNumberF (w+6) (I+6) (z+6) (o+6) 1 2 0) (.mem 0 5)))))))))))

theorem rowDepthS (s : Nat → V) (w I z o h d : Nat) :
    sat (rowDepthF w I z o h d) s ↔
      RowDepth (s w) (s I) (s z) (s o) (s h) (s d) := by
  simp only [rowDepthF,RowDepth,exS,andS,sat,rosterNumberS,valS,firstNumberS,push]

theorem rowDepth (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (gh : maps h w w) (dw : d ∈ w) :
    RowDepth w I z o h d := by
  refine stepInduction H hw (RowDepth w I z o h) (rowDepthF 1 2 3 4 5 0)
    (push w (push I (push z (push o fun _ => h)))) (by intro; simp only [rowDepthS,push]) ?_ ?_ d dw
  · exact fun i iw zi => ⟨i,iw,fun j _ _ _ _ ji _ _ _ => (zi j ji).elim⟩
  rintro i j iw _ ij ⟨r,rw,prev⟩
  obtain ⟨m,n,mw,nw,code⟩ := num.decode i iw
  obtain ⟨b,mb⟩ := total gh mw
  obtain ⟨l,lw,first⟩ := firstNumber H hw num (typed gh mb).2 nw
  obtain ⟨s,sw,ls⟩ := hw.1.2 l lw
  obtain ⟨t,tw,rt,st⟩ := jointLength H hw rw sw
  refine ⟨t,tw,?_⟩
  intro k m' n' b' l' kj pair' mb' key
  rcases (ij k).mp kj with ki|rfl
  · exact rt _ (prev k m' n' b' l' ki pair' mb' key)
  · obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ code pair'
    have eq := unique gh mb' mb
    subst b'
    rw [(first l').mp key]
    exact st _ (succMem ls)

def Sampled (k D m n u : V) : Prop :=
  ∃ v, rel D k m v ∧ (((void k ∨ lim k) ∧ val v n u) ∨
    ((∃ j, succ j k) ∧ n ∈ v ∧ void u))

def KeepsWindow (I z o k d D Y : V) : Prop :=
  (∀ i, i ≠ k → ∀ f, val D i f ↔ val Y i f) ∧
  ∀ j m n u, j ∈ d → PairNumber I z o j m n → (Sampled k D m n u ↔ Sampled k Y m n u)

theorem TrialCell.sample (nw : n ∈ w)
    (l : TrialCell w I z o x k b v) (r' : TrialCell w I z o y k b u)
    (dg : ∀ t, TrialDigit w I z o x b n t ↔ TrialDigit w I z o y b n t) (t : V) :
    (((void k ∨ lim k) ∧ val v n t) ∨ ((∃ j, succ j k) ∧ n ∈ v ∧ void t)) →
    (((void k ∨ lim k) ∧ val u n t) ∨ ((∃ j, succ j k) ∧ n ∈ u ∧ void t)) := by
  have ztest : ZeroTrial w I z o x b n ↔ ZeroTrial w I z o y b n :=
    ⟨fun ⟨a,da,za⟩ => ⟨a,(dg a).mp da,za⟩,fun ⟨a,da,za⟩ => ⟨a,(dg a).mpr da,za⟩⟩
  rintro (⟨zk|lk,vt⟩|⟨sk,nv,zt⟩)
  · have read {x v : V} (cell : TrialCell w I z o x k b v) : TrialReal w I z o x b v := by
      rcases cell with ⟨_,real⟩|⟨⟨j,jk⟩,_⟩|⟨lim',_⟩
      · exact real
      · exact (zk j (succMem jk)).elim
      · exact (lim'.1 zk).elim
    refine .inl ⟨.inl zk,((read r').2 n t).mpr ⟨nw,?_⟩⟩
    rcases (((read l).2 n t).mp vt).2 with ⟨z',p⟩|⟨nz,p⟩
    · exact .inl ⟨ztest.mp z',p⟩
    exact .inr ⟨fun h' => nz (ztest.mpr h'),p⟩
  · have read {x v : V} (cell : TrialCell w I z o x k b v) : TrialStream w I z o x b v :=
      ((cell.resolve_left fun e' => lk.1 e'.1).resolve_left fun e' => lk.2 e'.1).2
    exact .inl ⟨.inr lk,((read r').2 n t).mpr ⟨nw,(dg t).mp (((read l).2 n t).mp vt).2⟩⟩
  · have col := (r'.zero nw).mpr (ztest.mp ((l.zero nw).mp (.inr ⟨sk,nv⟩)))
    obtain ⟨j,jk⟩ := sk
    exact .inr ⟨⟨j,jk⟩,(col.resolve_left fun e' => e'.1.elim
      (fun zk => zk j (succMem jk)) (fun lk => lk.2 ⟨j,jk⟩)).2,zt⟩


end IU4102.Native
