import IU4102LockDemand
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



def TraceComponent (w I z o i c p₄ j A : V) : Prop :=
  ∀ x, x ∈ A ↔ maps x w w ∧ TraceDemand w I z o i c p₄ j x

theorem TraceComponent.isOpen (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ki : succ k i) (ia : i ∈ a) (jw : j ∈ w)
    (read : TraceComponent w I z o i c p₄ j A) : RealOpen w A := by
  intro r ra
  obtain ⟨gr,test⟩ := (read _).mp ra
  obtain ⟨m,n,mw,nw,dec⟩ := num.decode j jw
  by_cases eq : m = n
  · refine ⟨j,jw,?_⟩
    intro s gs _
    refine (read _).mpr ⟨gs,?_⟩
    intro x y code ne
    obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ dec code
    exact (ne eq).elim
  obtain ⟨Y,ry⟩ := total pair'.graphs.1 gr
  obtain ⟨Z,rz⟩ := total pair'.graphs.2 gr
  obtain ⟨b,bw,window⟩ := (test _ _ dec eq _ ry).window H hw num bank ki ia mw nw
    ((chart.space _).mp (typed pair'.graphs.1 ry).2)
  refine ⟨b,bw,?_⟩
  intro s gs rs
  refine (read _).mpr ⟨gs,?_⟩
  intro x y code _ D sd
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ dec code
  obtain ⟨T,st⟩ := total pair'.graphs.2 gs
  exact window _ ((chart.space _).mp (typed pair'.graphs.1 sd).2)
    (pair'.nearPair H hw num bank chart ry rz sd st bw rs).1

theorem TraceComponent.isDense (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a) (ad : AD w) (jw : j ∈ w)
    (sh : SharedLabels w a L W k c priv₀)
    (read : TraceComponent w I z o i c p₄ j A) : RealDense w A := by
  have hw := trees.nats
  obtain ⟨R',gr,get⟩ := partTests H hw ad num bank chart ka ki ia (Incident c)
    (both (siblingsF 3 4 5 6 7 2 0) (incidentF 8 0))
    (push a (push L (push W (push k fun _ => c))))
    (by intros; simp only [andS,siblingsS,incidentS,push]) sh.common
  have prod := pair'.splice.product
  obtain ⟨T',gt,run⟩ := doubleTests H hw gr prod.openProjection prod.swap.openProjection
  intro x b gx bw
  obtain ⟨y,gy,xy,pass⟩ := passInWord H hw ad gt gx bw
  obtain ⟨D,yd⟩ := total pair'.graphs.1 gy
  obtain ⟨a₀,ya,ad'⟩ := (pair'.fst y D).mp yd
  obtain ⟨a₁,yb⟩ := total prod.snd gy
  have parts := get _ _ ad' (run y a₀ a₁ ya yb pass).1
  exact ⟨y,gy,xy,(read _).mpr ⟨gy,(TraceDistinct.demands pair'.graphs num yd).mp
    (parts.distinct H hw) j jw⟩⟩

theorem traceTests (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ki : succ k i) (ia : i ∈ a) (ad : AD w) (sh : SharedLabels w a L W k c priv₀) :
    ∃ T, RealTests w T ∧ ∀ j r, j ∈ w →
      (row T j r ↔ maps r w w ∧ TraceDemand w I z o i c p₄ j r) := by
  obtain ⟨R',rr⟩ := graphSpace H w w
  obtain ⟨T,gt,test⟩ := codedGraph (A := el w)
    (T := fun A => (∀ y, y ∈ A → maps y w w) ∧ RealOpen w A ∧ RealDense w A)
    H ⟨w,fun _ => Iff.rfl⟩ (TraceComponent w I z o i c p₄)
    (.all (iffF (.mem 0 1) (both (mapsF 0 3 3) (traceDemandF 3 4 5 6 7 8 9 2 0))))
    (push w (push I (push z (push o (push i (push c fun _ => p₄))))))
    (by intros; simp only [TraceComponent,sat,iffS,andS,mapsS,traceDemandS,push])
    (by
      intro j jw
      obtain ⟨A,ra⟩ := sep H R' (TraceDemand w I z o i c p₄ j)
        (traceDemandF 1 2 3 4 5 6 7 8 0)
        (push w (push I (push z (push o (push i (push c (push p₄ fun _ => j)))))))
        (by intro; simp only [traceDemandS,push])
      have read : TraceComponent w I z o i c p₄ j A :=
        fun x => (ra _).trans (and_congr_left fun _ => rr x)
      exact ⟨A,⟨fun x xa => ((read x).mp xa).1,read.isOpen H trees.nats num bank chart pair' ki ia jw,
        read.isDense H trees num bank chart pair' ka ki ia ad jw sh⟩,fun B =>
        ⟨fun alt' => ext H fun x => (alt' x).trans (read x).symm,fun eq => eq.symm ▸ read⟩⟩)
  refine ⟨T,gt,?_⟩
  intro j r jw
  obtain ⟨A,ja⟩ := total gt jw
  have read := ((test _ _).mp ja).2 r
  exact ⟨fun ⟨B,jb,rb⟩ => read.mp (unique gt jb ja ▸ rb),fun h' => ⟨A,ja,read.mpr h'⟩⟩


end IU4102.Native
