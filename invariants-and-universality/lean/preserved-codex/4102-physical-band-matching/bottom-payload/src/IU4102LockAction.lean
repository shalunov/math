import IU4102LockCodes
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



def StripColumn (w I z o N k b u v h r t : V) : Prop :=
  ∃ x y, val u r x ∧ val v r y ∧ CopyStrip w I z o N k b h x y t

def stripColumnF (w I z o N k b u v h r t : Nat) : F :=
  ex (ex (both (valF (u+2) (r+2) 1) (both (valF (v+2) (r+2) 0)
    (copyStripF (w+2) (I+2) (z+2) (o+2) (N+2) (k+2) (b+2) (h+2) 1 0 (t+2)))))

theorem stripColumnS (ρ : Nat → V) (w I z o N k b u v h r t : Nat) :
    sat (stripColumnF w I z o N k b u v h r t) ρ ↔
      StripColumn (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ b) (ρ u) (ρ v) (ρ h) (ρ r) (ρ t) := by
  simp only [stripColumnF,StripColumn,exS,andS,valS,copyStripS,push]

theorem stripId (H : ZF V) (w : V) :
    ∃ f, OpenParam w f ∧ ∀ x, maps x w w → val f x x := by
  obtain ⟨A,ga⟩ := graphSpace H w w
  obtain ⟨f,gf,read⟩ := codedGraph (A := RealStream w) (T := RealStream w)
    H ⟨A,ga⟩ (fun x y => y = x) (.eq 0 1) (fun _ => A)
    (by intros; simp only [sat,push]) (fun x gx => ⟨x,gx,fun _ => Iff.rfl⟩)
  refine ⟨f,⟨gf,?_,?_⟩,fun x gx => (read x x).mpr ⟨gx,rfl⟩⟩
  · intro x y k xy kw
    cases ((read _ _).mp xy).2
    refine ⟨k,kw,?_⟩
    intro r t rt
    cases ((read _ _).mp rt).2
    exact id
  intro x y k xy kw
  cases ((read _ _).mp xy).2
  exact ⟨k,kw,fun t gt eq => ⟨t,(read _ _).mpr ⟨gt,rfl⟩,eq⟩⟩

theorem FitStrip.operator (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (prod : StreamProduct w u v)
    (fit : FitStrip w a L W k b h) :
    ∃ f, OpenParam w f ∧ ∀ r t, val f r t ↔ StripColumn w I z o N k b u v h r t := by
  have hw := trees.nats
  obtain ⟨gh,U,gu,law,send⟩ := fit
  have per : TreeAction w a L W U := ⟨⟨gu⟩,law⟩
  obtain ⟨g,lg⟩ := liftGraph H num bank per trees
  obtain ⟨id',oid,id'v⟩ := stripId H w
  obtain ⟨e,oe,step⟩ := prod.openCoupling H hw prod (lg.isOpen H num bank per trees) oid
  obtain ⟨M,mask⟩ := bank.strip H k b
  obtain ⟨j,mix⟩ := splicer H prod M
  obtain ⟨f,of',after⟩ := oe.after H mix.openMap
  have atPair {r x y t : V} (rx : val u r x) (ry : val v r y) :
      val f r t ↔ CopyStrip w I z o N k b h x y t := by
    obtain ⟨z',xz⟩ := total lg.fn (typed prod.fst rx).2
    have gy := (typed prod.snd ry).2
    obtain ⟨l,lz,ly⟩ := prod.pair z' y (typed lg.fn xz).2 gy
    have rl := step r x y z' y l rx ry xz (id'v _ gy) lz ly
    rw [lg.spliceStrip H trees num bank ki ia zk mask per send xz gh,← mix.atPair lz ly,after]
    exact ⟨fun ⟨d,rd,dt⟩ => (unique oe.fn rd rl) ▸ dt,fun lt => ⟨l,rl,lt⟩⟩
  refine ⟨f,of',?_⟩
  intro r t
  constructor
  · intro rt
    obtain ⟨x,rx⟩ := total prod.fst (typed of'.fn rt).1
    obtain ⟨y,ry⟩ := total prod.snd (typed of'.fn rt).1
    exact ⟨x,y,rx,ry,(atPair rx ry).mp rt⟩
  rintro ⟨_,_,rx,ry,step'⟩
  exact (atPair rx ry).mpr step'


end IU4102.Native
