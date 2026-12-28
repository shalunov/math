import IU4102NativeProjectedMotion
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



/-- At a nonzero split, a citation names the actual transported
stream, not the source digit in the untransported column. -/
def StripActionCites (w I z o N L W U x t k d : V) : Prop :=
  ∀ j l n q v, j ∈ d → CellPosition w I z o N j k l n →
    TransportedColumn w I z o N L W U x k l q →
    (val t j v ↔ val q n v)

theorem CodeMotion.citesStripAction (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (per : TreeAction w a L W U)
    (gx : maps x w w) (move : CodeMotion w I z o N L W U x y)
    (head' : ∀ j, j ∈ M ↔ j ∈ w ∧ HeadMask w I z o N i j)
    (same : SameWord y t M) :
    StripActionCites w I z o N L W U x t k d := by
  intro j l n q v _ pos tr
  obtain ⟨b,lb⟩ := bank.slot (pos.extent bank).2.1 (pos.extent bank).2.2.1
  have stream := move.readColumn H num bank per trees gx lb tr
  exact (same j v ((pos.head num bank head').mpr (succMem ki))).symm.trans
    ((pos.digit H trees.nats num bank lb y v).symm.trans
      ((and_iff_right pos.1).symm.trans (stream.2 n v).symm))

def PhysicalRelativeStart (w a L W I z o N k u v p₄ p₅ D₀ D₁ r : V) : Prop :=
  ∀ U₀ U₁ Y₀ Y₁, DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U₁ D₁ Y₁ →
    BankBelow U₀ U₁ k →
    ∃ s, maps s w w ∧ ∀ d, d ∈ w →
      (∀ x y l m, val u r x → val v r y → val u s l → val v s m →
        StripActionCites w I z o N L W U₀ x l k d ∧
        StripActionCites w I z o N L W U₁ y m k d) ∧
      ∀ J₀ J₁, MarkBank w a L W J₀ → MarkBank w a L W J₁ →
      ∃ S₀ S₁, MarkBank w a L W S₀ ∧ MarkBank w a L W S₁ ∧
        IncludesMarks J₀ S₀ ∧ IncludesMarks J₁ S₁ ∧
        PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d

theorem IndependentChart.physicalStartAtSplit (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a)
    (r₀ : val p₄ r A) (r₁ : val p₅ r G)
    (left : RawBelow A D₀ i) (right' : RawBelow G D₁ i) :
    PhysicalRelativeStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r := by
  intro U₀ U₁ Y₀ Y₁ mv₀ mv₁ agree
  let prod := pair'.splice.product
  have sub' : sub k i := fun j jk => (ki j).mpr (.inl jk)
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨M,head'⟩ := headMask H w I z o N i
  obtain ⟨x,rx,_⟩ := (pair'.fst _ _).mp r₀
  obtain ⟨y,ry⟩ := total prod.snd (typed prod.fst rx).1
  obtain ⟨g₀,l₀⟩ := liftGraph H num bank mv₀.per trees
  obtain ⟨g₁,l₁⟩ := liftGraph H num bank mv₁.per trees
  obtain ⟨x₀,xx⟩ := total l₀.fn (typed prod.fst rx).2
  obtain ⟨x₁,yy⟩ := total l₁.fn (typed prod.snd ry).2
  have mx := ((l₀.read _ _).mp xx).2
  have my' := ((l₁.read _ _).mp yy).2
  obtain ⟨q,q₀,q₁⟩ := prod.pair x₀ x₁ mx.1 my'.1
  obtain ⟨Z₀,zq₀⟩ := total pair'.graphs.1 (typed prod.fst q₀).1
  obtain ⟨Z₁,zq₁⟩ := total pair'.graphs.2 (typed prod.fst q₀).1
  obtain ⟨a₀,a₁⟩ := pair'.moveProjectedPair H trees num bank chart mask ka
    mv₀.per mv₁.per agree rx ry q₀ q₁ mx my' r₀ r₁ zq₀ zq₁
  obtain ⟨s,gs,locks,sy,st⟩ := pair'.startLockedAtSplit H trees num bank chart mask head' sub' ia
    zq₀ zq₁ ((chart.space _).mpr mv₀.target) ((chart.space _).mpr mv₁.target)
    (a₀.below H trees mv₀ ia (fun _ _ _ _ => Iff.rfl) left)
    (a₁.below H trees mv₁ ia (fun _ _ _ _ => Iff.rfl) right')
  refine ⟨s,gs,?_⟩
  intro d dw
  constructor
  · intro x' y' l m rx' ry' sl sm
    cases unique prod.fst rx rx'
    cases unique prod.snd ry ry'
    obtain ⟨xl,ym⟩ := locks _ _ _ _ q₀ q₁ sl sm
    exact ⟨mx.citesStripAction H trees num bank ki mv₀.per (typed prod.fst rx).2 head' xl,
      my'.citesStripAction H trees num bank ki mv₁.per (typed prod.snd ry).2 head' ym⟩
  intro J₀ J₁ m₀ m₁
  obtain ⟨S₀,b₀,inc₀,win₀⟩ := m₀.recordWindow H trees num bank mv₀ dw
  obtain ⟨S₁,b₁,inc₁,win₁⟩ := m₁.recordWindow H trees num bank mv₁ dw
  exact ⟨S₀,S₁,b₀,b₁,inc₀,inc₁,sy,st,mv₀,mv₁,agree,b₀.1,b₁.1,dw,win₀,win₁⟩

#print axioms IndependentChart.physicalStartAtSplit
end IU4102.Native
