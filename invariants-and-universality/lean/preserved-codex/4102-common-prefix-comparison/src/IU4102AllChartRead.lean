import IU4102AllTable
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

def TableValue (T p q x k U : V) : Prop :=
  ∃ A B C, val T p A ∧ val A q B ∧ val B x C ∧ val C k U

structure ChartTable (w X θ F₀ t Z P T : V) : Prop where
  points : ∀ x, x ∈ Z ↔ maps x w w
  charts : ∀ p, p ∈ P ↔ graph p (RealStream w) (el X)
  code : AllTable w θ F₀ t Z P T

theorem chartTable (H : ZF V) (w X θ F₀ t : V) :
    ∃ Z P T, ChartTable w X θ F₀ t Z P T := by
  obtain ⟨Z,eZ⟩ := graphSpace H w w
  obtain ⟨P,eP⟩ := graphSpace H Z X
  obtain ⟨T,read⟩ := allTableExists H w θ F₀ t Z P
  refine ⟨Z,P,T,eZ,?_,(read T).mpr rfl⟩
  intro p
  refine (eP p).trans ?_
  have eq : el Z = RealStream w := funext fun x => propext (eZ x)
  unfold maps
  rw [eq]

theorem ChartTable.read (table : ChartTable w X θ F₀ t Z P T) (ch : RawChart w X p q)
    (gx : maps x w w) (kw : k ∈ w) (U : V) :
    TableValue T p q x k U ↔ ForcedVector w θ F₀ t p q x k U := by
  have pp := (table.charts p).mpr ch.1
  have qq := (table.charts q).mpr ch.2
  have xx := (table.points x).mpr gx
  constructor
  · rintro ⟨A,B,C,pa,qb,xc,ku⟩
    have a' := ((table.code.2 p A).mp pa).2
    have b' := ((a'.2 q B).mp qb).2
    have c' := ((b'.2 x C).mp xc).2
    exact ((c'.2 k U).mp ku).2
  intro vec
  obtain ⟨A,pa⟩ := total table.code.1 pp
  have a' := ((table.code.2 p A).mp pa).2
  obtain ⟨B,qb⟩ := total a'.1 qq
  have b' := ((a'.2 q B).mp qb).2
  obtain ⟨C,xc⟩ := total b'.1 xx
  have c' := ((b'.2 x C).mp xc).2
  exact ⟨A,B,C,pa,qb,xc,(c'.2 k U).mpr ⟨kw,vec⟩⟩

theorem ChartTable.monotone (table : ChartTable w X θ F₀ t Z P T) (ch : RawChart w X p q)
    (gx : maps x w w) (kw : k ∈ w) (gy : maps y w w) (lw : l ∈ w)
    (xy : SameWord x y k) (kl : sub k l) (vx : TableValue T p q x k U)
    (vy : TableValue T p q y l U') : sub U U' := by
  intro i iu
  obtain ⟨it,pos⟩ := (((table.read ch gx kw U).mp vx) i).mp iu
  exact (((table.read ch gy lw U').mp vy) i).mpr ⟨it,HoldsOn.narrow pos xy kl⟩

theorem ChartTable.joint (H : ZF V) (hw : omega w) (table : ChartTable w X θ F₀ t Z P T)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (gx : maps x w w) (kw : k ∈ w) :
    ∃ U₀ U₁ U₂, TableValue T u₀ u₂ x k U₀ ∧ TableValue T u₁ u₂ x k U₁ ∧
      TableValue T u₀ u₁ x k U₂ ∧ JointVectors w θ F₀ t u₀ u₁ u₂ x k U₀ U₁ U₂ := by
  obtain ⟨U₀,U₁,U₂,vec⟩ := jointVectors H hw ls gt l r' m x k
  exact ⟨U₀,U₁,U₂,(table.read ⟨l,m⟩ gx kw _).mpr vec.1,
    (table.read ⟨r',m⟩ gx kw _).mpr vec.2.1,
    (table.read ⟨l,r'⟩ gx kw _).mpr vec.2.2.1,vec⟩


end IU4102.Native
