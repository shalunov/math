import IU4102MatchLive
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


def CanTrace (J X h : V) : Prop := ∃ x, x ∈ X ∧ TraceAgrees J h x

def Commit (w J X D i h m : V) : Prop :=
  m ∈ w ∧ (CanTrace J X h → ∀ p, appendAt h i m p →
    ∃ x, x ∈ X ∧ TraceAgrees J p x ∧
      ∀ y, maps y w w → TraceAgrees J p y → SameWord x y i ∧ row D i y)

def FirstCommit (w J X D i h m : V) : Prop :=
  Commit w J X D i h m ∧ ∀ n, n ∈ m → ¬ Commit w J X D i h n

def canTraceF (J X h : Nat) : F :=
  ex (both (.mem 0 (X+1)) (traceAgreesF (J+1) (h+1) 0))

theorem canTraceS (s : Nat → V) (J X h : Nat) :
    sat (canTraceF J X h) s ↔ CanTrace (s J) (s X) (s h) := by
  simp only [canTraceF,CanTrace,exS,andS,sat,traceAgreesS,push]

def commitF (w J X D i h m : Nat) : F :=
  both (.mem m w) (.imp (canTraceF J X h)
    (.all (.imp (appendAtF (h+1) (i+1) (m+1) 0)
      (ex (both (.mem 0 (X+2)) (both (traceAgreesF (J+2) 1 0)
        (.all (.imp (mapsF 0 (w+3) (w+3)) (.imp (traceAgreesF (J+3) 2 0)
          (both (internalSameWordF 1 0 (i+3)) (rowF (D+3) (i+3) 0)))))))))))

theorem commitS (s : Nat → V) (w J X D i h m : Nat) :
    sat (commitF w J X D i h m) s ↔ Commit (s w) (s J) (s X) (s D) (s i) (s h) (s m) := by
  simp only [commitF,Commit,andS,canTraceS,sat,appendAtS,exS,traceAgreesS,mapsS,internalSameWordS,rowS,push]

def firstCommitF (w J X D i h m : Nat) : F :=
  both (commitF w J X D i h m) (.all (.imp (.mem 0 (m+1))
    (.imp (commitF (w+1) (J+1) (X+1) (D+1) (i+1) (h+1) 0) .bot)))

theorem firstCommitS (s : Nat → V) (w J X D i h m : Nat) :
    sat (firstCommitF w J X D i h m) s ↔ FirstCommit (s w) (s J) (s X) (s D) (s i) (s h) (s m) := by
  simp only [firstCommitF,FirstCommit,andS,sat,commitS,push,Not]

def DenseAt (w X D : V) : Prop :=
  ∀ x k i, x ∈ X → k ∈ w → i ∈ w →
    ∃ y b, y ∈ X ∧ SameWord x y k ∧ Served w D i y b

theorem MoveIndex.relativeStep (H : ZF V) (hw : omega w) (index : MoveIndex w J)
    (space : ∀ x, x ∈ X → maps x w w) (dense : DenseAt w X D) :
    stepFn (FirstCommit w J X D) w w := by
  intro i iw h gh
  have can : ∃ m, Commit w J X D i h m := by
    by_cases live : CanTrace J X h
    · obtain ⟨x,xx,tx⟩ := live
      obtain ⟨k,kw,cut⟩ := index.clopen H hw iw gh
      obtain ⟨y,b,yy,same,served⟩ := dense _ _ _ xx kw iw
      obtain ⟨j,jw,ij⟩ := hw.1.2 _ iw
      obtain ⟨a,aw,ja,ba⟩ := jointLength H hw jw served.1
      have ia := ja i (succMem ij)
      obtain ⟨m,mw,force⟩ := index.liveMove H hw iw gh (space _ yy) aw ia ((cut _ _ same).mp tx)
      refine ⟨m,mw,?_⟩
      intro _ p ap
      obtain ⟨ty,go⟩ := force p ap
      refine ⟨y,yy,ty,?_⟩
      intro z gz tz
      have word := go z gz tz
      exact ⟨word.cut (fun _ ri => ja _ ((ij _).mpr (.inl ri))),served.2 z gz (word.cut ba)⟩
    exact ⟨i,iw,fun c => (live c).elim⟩
  obtain ⟨m,ok⟩ := can
  obtain ⟨A,read⟩ := sep H w (Commit w J X D i h) (commitF 1 2 3 4 5 6 0)
    (push w (push J (push X (push D (push i (fun _ => h)))))) (by intro; simp only [commitS,push])
  obtain ⟨u,ua,least⟩ := H.2.1 A (fun no => no m ((read m).mpr ⟨ok.1,ok⟩))
  obtain ⟨uw,good⟩ := (read u).mp ua
  have s : FirstCommit w J X D i h u :=
    ⟨good,fun n nu f => least n nu ((read n).mpr ⟨f.1,f⟩)⟩
  refine ⟨u,uw,fun n nw => ⟨?_,fun eq => eq.symm ▸ s⟩⟩
  intro t
  rcases comparable H (omegaOrd H hw) nw uw with (nu|eq)|un
  · exact (s.2 n nu t.1).elim
  · exact eq
  · exact (t.2 u un s.1).elim


end IU4102.Native
