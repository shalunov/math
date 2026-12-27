import IU4102PhysicalChart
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


def DuplicateNode (E J i : V) : Prop :=
  ∃ m n, SameNode E J J i m n ∧ m ≠ n

def duplicateNodeF (E J i : Nat) : F :=
  ex (ex (both (sameNodeF (E+2) (J+2) (J+2) (i+2) 1 0) (.imp (.eq 1 0) .bot)))

theorem duplicateNodeS (s : Nat → V) (E J i : Nat) :
    sat (duplicateNodeF E J i) s ↔
      DuplicateNode (s E) (s J) (s i) := by
  simp only [duplicateNodeF,DuplicateNode,exS,andS,sameNodeS,sat,Ne,Not,push]

theorem PhysicalChart.simple (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (free : FreeColumns w I z o x) (dj : val B D J) :
    SimplePrefix E J a := by
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B D D J J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,dj⟩
  have forbids (i : V) (no : ¬ DuplicateNode E J i) (f : V) (jf : val J i f) :
      DistinctNodes E i f := by
    intro m n v l mv nl eq
    exact Classical.byContradiction fun ne => no ⟨m,n,⟨f,f,v,l,jf,jf,mv,nl,eq⟩,ne⟩
  intro i ia f jf
  apply forbids i _ f jf
  intro dup
  obtain ⟨k,ka,⟨m,n,node,ne⟩,below⟩ := firstExists H ha (DuplicateNode E J)
    (duplicateNodeF 1 2 0) (push E fun _ => J)
    (by intro; simp only [duplicateNodeS,push]) ⟨i,ia,dup⟩
  have s : SimplePrefix E J k := fun b bk => forbids b (below b bk)
  obtain ⟨_,mw,nw⟩ := dgm.extent node
  obtain ⟨v,mv⟩ := dgm.lraw.cellAt ka mw
  obtain ⟨u,nu⟩ := dgm.lraw.cellAt ka nw
  have eq := dgm.reflectCell H ka (fun _ _ _ => Iff.rfl) s node mv nu
  obtain ⟨b,mb⟩ := bank.slot ka mw
  obtain ⟨d,nd⟩ := bank.slot ka nw
  have bd := (free.noCollision H hw num (typed chart.fn xd).1 (bank.typeOf mb).2.2
      (bank.typeOf nd).2.2 ((chart.cell bank xd mb).mp mv) ((chart.cell bank xd nd).mp nu)).mp eq
  subst d
  exact ne (bank.distinct num mb nd).2

theorem rawByCells (H : ZF V) (rd : RawAddressData w a D) (rt : RawAddressData w a T)
    (ia : i ∈ a) (copy : ∀ m v, m ∈ w → rel D i m v → rel T i m v) :
    ∀ f, val D i f ↔ val T i f := by
  obtain ⟨g,dg⟩ := total rd.family ia
  obtain ⟨h,th⟩ := total rt.family ia
  have gd := rd.roster dg
  have gt := rt.roster th
  have one (m v : V) (mv : val g m v) : val h m v :=
    (rt.readCell th).mp (copy m v (typed gd mv).1 ⟨g,dg,mv⟩)
  have eq : g = h := by
    apply graphValUnique H gd gt
    intro m v
    refine ⟨one m v,?_⟩
    intro mv
    obtain ⟨u,mu⟩ := total gd (typed gt mv).1
    exact (unique gt (one m u mu) mv) ▸ mu
  subst h
  exact fun _ => ⟨fun v => (unique rd.family dg v) ▸ th,fun v => (unique rt.family th v) ▸ dg⟩


end IU4102.Native
