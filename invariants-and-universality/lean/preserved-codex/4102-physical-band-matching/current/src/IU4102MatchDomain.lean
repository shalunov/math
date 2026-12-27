import IU4102MatchClosedType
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

variable {P' : V}

theorem GreedyRun.follow (H : ZF V) (hw : omega w)
    (run : GreedyRun w P r x) (gr : maps r w w) (gy : maps y w w)
    (yp : y ∈ P) (dw : d ∈ w) (xy : SameWord x y d) :
    ∃ s, maps s w w ∧ SameWord r s d ∧ GreedyRun w P s y := by
  obtain ⟨s,gs,read⟩ := fixedHead H gr d gy
  have join := (read _).mpr rfl
  refine ⟨s,gs,join.head,gy,?_⟩
  intro i iw m im
  by_cases id : i ∈ d
  · have sub' : sub i d := (ordMember (omegaOrd H hw) dw).1 i id
    exact (run.2 i iw m ((xy _ _ id).mpr im)).transport (xy.cut sub')
      (fun _ => join.head _ _ id)
  exact ⟨(typed gy im).2,.inl ⟨(join.tail id m).mpr im,y,yp,SameWord.refl _ _,im⟩⟩

def TypedDomain (w X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ P : V) : Prop :=
  ∀ r, r ∈ P ↔ maps r w w ∧ ∃ x y, val p₄ r x ∧ val p₅ r y ∧
    x ∈ X ∧ y ∈ X ∧ TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ x y

theorem typedDomain (H : ZF V) (w X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ : V) :
    ∃ P, TypedDomain w X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ P := by
  obtain ⟨B,_,read⟩ := typedSpace H X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨P,spec⟩ := sep H R (fun r => ∃ x y, val p₄ r x ∧ val p₅ r y ∧ val B x y)
    (ex (ex (both (valF 3 2 1) (both (valF 4 2 0) (valF 5 1 0)))))
    (push p₄ (push p₅ (fun _ => B))) (by intro; simp only [exS,andS,valS,push])
  refine ⟨P,?_⟩
  intro r
  simp only [spec,read,rs]

theorem TypedDomain.closed (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (domain : TypedDomain w X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ P)
    (gr : maps r w w) (approx : ∀ d, d ∈ w → ∃ s, s ∈ P ∧ SameWord s r d) :
    r ∈ P := by
  obtain ⟨Y,ry⟩ := total pair'.graphs.1 gr
  obtain ⟨Z,rz⟩ := total pair'.graphs.2 gr
  obtain ⟨yx,zx,pre⟩ := (pair'.coverage H hw num bank chart mask (ha.1 _ ka) Y Z).mp ⟨r,ry,rz⟩
  refine (domain r).mpr ⟨gr,Y,Z,ry,rz,yx,zx,?_⟩
  apply Synchronized.typed H hw num bank ((chart.space _).mp yx) ((chart.space _).mp zx)
    ka ki ij wing mid pre
  intro d dw
  obtain ⟨s,sp,same⟩ := approx d dw
  obtain ⟨_,A,B,sa,sb,ax,bx,ok⟩ := (domain s).mp sp
  obtain ⟨left,right'⟩ := pair'.nearPair H hw num bank chart sa sb ry rz dw same
  exact ⟨A,B,(chart.space _).mp ax,(chart.space _).mp bx,left,right',ok⟩


end IU4102.Native
