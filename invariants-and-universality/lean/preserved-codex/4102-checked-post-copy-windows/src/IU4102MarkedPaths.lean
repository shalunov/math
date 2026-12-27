import IU4102ProtectedAssignments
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



def MarkedTarget (S U i n : V) : Prop :=
  ∃ m, row S i m ∧ rel U i m n

/-- The addressed location of the entire prefix through digit n,
including its physical rank and parent-relative slot. -/
def MarkedPathDigit (w L W S i p n : V) : Prop :=
  ∀ r m, PhysicalLocation w L W i p n r m → row S r m

def RecordedCell (w L W S U D i t n : V) : Prop :=
  ∃ m, row S i m ∧ rel U i m t ∧
    (∀ k, succ k i → MarkedTarget S U k n) ∧
    (lim i → ∀ p, rel D i m p → MarkedPathDigit w L W S i p n)

def RecordedWindow (w L W I z o N S U D b : V) : Prop :=
  ∀ l i t n, l ∈ b → CellPosition w I z o N l i t n → RecordedCell w L W S U D i t n

theorem MarkedPathDigit.preserve (marked : MarkedPathDigit w L W S i p n)
    (keep : KeepsAssignments S U U') (old : MovedPath w L W U i p x)
    (new' : MovedPath w L W U' i p y) : ∀ d, val x n d ↔ val y n d := by
  have one (d : V) (nd : val x n d) : val y n d := by
    obtain ⟨nw,t,⟨r,m,l,e,loc,ml,re,tl⟩,td⟩ := (old.2 n d).mp nd
    exact (new'.2 n d).mpr ⟨nw,t,⟨r,m,l,e,loc,keep _ _ _ (marked r m loc) ml,re,tl⟩,td⟩
  intro d
  refine ⟨one d,?_⟩
  intro nd
  obtain ⟨v,nv⟩ := total old.1 (typed new'.1 nd).1
  exact unique new'.1 (one v nv) nd ▸ nv

theorem RecordedCell.preserve (H : ZF V)
    (old : DiagramMove w a L W U D X) (new' : DiagramMove w a L W U' D Y)
    (keep : KeepsAssignments S U U') (record : RecordedCell w L W S U D i t n)
    (tx : rel X i t x) (ty' : rel Y i t y) :
    (ColumnZero i x n ↔ ColumnZero i y n) ∧ (lim i → ∀ d, val x n d ↔ val y n d) := by
  obtain ⟨m,sm,mt,lower,paths⟩ := record
  obtain ⟨ia,mw,_⟩ := old.per.types mt
  obtain ⟨p,mp⟩ := old.source.cellAt ia mw
  have mt' := keep _ _ _ sm mt
  have left := old.cell mt mp tx
  have right' := new'.cell mt' mp ty'
  have digit (dig : void i ∨ lim i) (d : V) : val x n d ↔ val y n d := by
    rcases dig with zi|li
    · have same {B' u : V} (v : MovedCell w L W B' i p u) : u = p := by
        rcases v with ⟨_,eq⟩|⟨k,ki,_⟩|⟨l',_⟩
        · exact eq
        · exact (zi k (succMem ki)).elim
        exact (l'.1 zi).elim
      rw [same left,same right']
    have read {B' u : V} (v : MovedCell w L W B' i p u) : MovedPath w L W B' i p u :=
      ((v.resolve_left (fun z' => li.1 z'.1)).resolve_left (fun ⟨k,ki,_⟩ => li.2 ⟨k,ki⟩)).2
    exact (paths li p mp).preserve keep (read left) (read right') d
  have bit (si : ∃ k, succ k i) : n ∈ x ↔ n ∈ y := by
    obtain ⟨k,ki⟩ := si
    obtain ⟨b,sb,bn⟩ := lower k ki
    have link {Z u : V} (raw : RawAddressData w a Z) (tu : rel Z i t u) : LinkBit Z i t n ↔ n ∈ u :=
      ⟨fun ⟨v,tv,nv⟩ => raw.cellUnique tv tu ▸ nv,fun nu => ⟨u,tu,nu⟩⟩
    exact (link old.target tx).symm.trans ((old.link H ki mt bn).symm.trans
      ((new'.link H ki mt' (keep _ _ _ sb bn)).trans (link new'.target ty')))
  refine ⟨?_,fun li => digit (.inr li)⟩
  constructor
  · rintro (⟨dig,v,nv,zv⟩|⟨si,nx⟩)
    · exact .inl ⟨dig,v,(digit dig v).mp nv,zv⟩
    exact .inr ⟨si,(bit si).mp nx⟩
  rintro (⟨dig,v,nv,zv⟩|⟨si,ny⟩)
  · exact .inl ⟨dig,v,(digit dig v).mpr nv,zv⟩
  exact .inr ⟨si,(bit si).mpr ny⟩

theorem RecordedWindow.near (H : ZF V)
    (old : DiagramMove w a L W U D X) (new' : DiagramMove w a L W U' D Y)
    (keep : KeepsAssignments S U U')
    (win : RecordedWindow w L W I z o N S U D b) : Near w I z o N b X Y :=
  fun l i t n _ _ lb pos tx ty' => (win l i t n lb pos).preserve H old new' keep tx ty'

end IU4102.Native
