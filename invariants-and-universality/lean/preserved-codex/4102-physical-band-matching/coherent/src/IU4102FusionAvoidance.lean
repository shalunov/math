import IU4102AllHeightWindows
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



/-- Exclude a fixed zero-profile from a designated slot. -/
def DiffersAt (w k x y : V) : Prop :=
  ∃ n, n ∈ w ∧ ¬ (ColumnZero k x n ↔ ColumnZero k y n)

def AvoidsSlot (w p₄ k t v r : V) : Prop :=
  ∃ Y x, val p₄ r Y ∧ rel Y k t x ∧ DiffersAt w k x v

theorem avoidSet (H : ZF V) (w p₄ k t v : V) :
    ∃ A : V, ∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w p₄ k t v r := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨A,hA⟩ := sep H X (AvoidsSlot w p₄ k t v)
    (ex (ex (both (valF 4 2 1) (both (relF 1 5 6 0)
      (ex (both (.mem 0 4) (.imp (iffF (columnZeroF 6 1 0) (columnZeroF 6 8 0)) .bot)))))))
    (push w (push p₄ (push k (push t fun _ => v))))
    (by intro r; simp only [AvoidsSlot,DiffersAt,exS,andS,valS,relS,sat,iffS,columnZeroS,Not,push])
  exact ⟨A,fun r => (hA r).trans (and_congr_left fun _ => hX r)⟩

theorem oppositeNat (hw : omega w) (P : Prop) : ∃ v : V, v ∈ w ∧ ¬ (void v ↔ P) := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  by_cases hP : P
  · obtain ⟨o,ow,zo⟩ := hw.1.2 _ zw
    exact ⟨o,ow,fun eq => eq.mpr hP z (succMem zo)⟩
  exact ⟨z,zw,fun eq => hP (eq.mp zz)⟩

theorem slotOpen (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (tw : t ∈ w)
    (read : ∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w p₄ k t x r) : RealOpen w A := by
  intro r ra
  obtain ⟨gr,Y,y,ry,ty',n,nw,ne⟩ := (read r).mp ra
  obtain ⟨l,pos⟩ := bank.position H hw num ka tw nw
  obtain ⟨b,bw,lb⟩ := hw.1.2 _ (pos.extent bank).1
  obtain ⟨Z,rz⟩ := total pair'.graphs.2 gr
  refine ⟨b,bw,?_⟩
  intro s gs rs
  obtain ⟨D,sd⟩ := total pair'.graphs.1 gs
  obtain ⟨T,st⟩ := total pair'.graphs.2 gs
  obtain ⟨q,tq⟩ := ((chart.space D).mp (typed pair'.graphs.1 sd).2).cellAt ka tw
  have near := (pair'.nearPair H hw num bank chart ry rz sd st bw rs).1
  have eq := (near _ _ _ _ _ _ (succMem lb) pos ty' tq).1
  exact (read s).mpr ⟨gs,D,q,sd,tq,n,nw,fun h' => ne (eq.trans h')⟩

theorem slotDense (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (tw : t ∈ w)
    (read : ∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w p₄ k t x r) : RealDense w A := by
  intro r b gr bw
  obtain ⟨n,nw,bound⟩ := slotBound H hw num bank bw
  obtain ⟨l,pos⟩ := bank.position H hw num ka tw nw
  have lb : l ∉ b := fun bad => noSelfMem H _ (bound _ _ _ _ bad pos).2
  obtain ⟨q,qw,opp⟩ := oppositeNat hw (ColumnZero k x n)
  have prod := pair'.splice.product
  obtain ⟨a₀,ra⟩ := total prod.fst gr
  obtain ⟨a₁,rb⟩ := total prod.snd gr
  obtain ⟨a₂,ga,lq,eq⟩ := changeDigit H (typed prod.fst ra).2 (pos.extent bank).1 qw
  obtain ⟨s,sa,sb⟩ := prod.pair a₂ a₁ ga (typed prod.snd rb).2
  have gs := (typed prod.fst sa).1
  have rs := (prod.prefixEq _ _ _ _ _ _ _ ra rb sa sb bw).mpr
    ⟨fun j d jb => eq j (fun same => lb (same ▸ jb)) d,fun _ _ _ => Iff.rfl⟩
  obtain ⟨D,ad'⟩ := total chart.fn ga
  obtain ⟨y,ty'⟩ := ((chart.space D).mp (typed chart.fn ad').2).cellAt ka tw
  obtain ⟨c,tc,_⟩ := pos.2
  have same := pos.vacant H hw num bank tc ((chart.cell bank ad' tc).mp ty')
  have vacant : void q ↔ VacantDigit a₂ l := by
    refine ⟨fun zq => ⟨q,lq,zq⟩,?_⟩
    rintro ⟨d,ld,zd⟩
    exact unique ga ld lq ▸ zd
  exact ⟨s,gs,rs,(read s).mpr ⟨gs,D,y,(pair'.fst s D).mpr ⟨a₂,sa,ad'⟩,ty',n,nw,
    fun h' => opp (vacant.trans (same.trans h'))⟩⟩

/-- This is a real test, already a single open component repeated. -/
theorem IndependentChart.excludeSlot (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (tw : t ∈ w) (x : V) :
    ∃ T, RealTests w T ∧ ∀ i r, i ∈ w →
      (row T i r ↔ maps r w w ∧ AvoidsSlot w p₄ k t x r) := by
  obtain ⟨A,read⟩ := avoidSet H w p₄ k t x
  obtain ⟨T,gt,test⟩ := constantGraph (A := el w)
    (B := fun C => (∀ y, y ∈ C → maps y w w) ∧ RealOpen w C ∧ RealDense w C) H
    ⟨w,fun _ => Iff.rfl⟩ (c := A) ⟨fun _ yA => ((read _).mp yA).1,
      slotOpen H hw num bank chart pair' ka tw read,slotDense H hw num bank chart pair' ka tw read⟩
  refine ⟨T,gt,?_⟩
  intro i r iw
  rw [← read r]
  constructor
  · rintro ⟨B,ib,rb⟩
    exact ((test _ _).mp ib).2 ▸ rb
  exact fun ra => ⟨A,(test _ _).mpr ⟨iw,rfl⟩,ra⟩

end IU4102.Native
