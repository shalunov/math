import IU4102DiagramTests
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


def FibreRequirement (p A i h D : V) : Prop :=
  (∃ x, val p x D ∧ sub h x) → ∃ x, val p x D ∧ sub h x ∧ row A i x

def fibreRequirementF (p A i h D : Nat) : F :=
  .imp (ex (both (valF (p+1) 0 (D+1)) (subF (h+1) 0)))
    (ex (both (valF (p+1) 0 (D+1)) (both (subF (h+1) 0) (rowF (A+1) (i+1) 0))))

theorem fibreRequirementS (s : Nat → V) (p A i h D : Nat) :
    sat (fibreRequirementF p A i h D) s ↔
      FibreRequirement (s p) (s A) (s i) (s h) (s D) := by
  simp only [fibreRequirementF,FibreRequirement,sat,exS,andS,valS,subS,rowS,push]

def IndexedFibre (w I z o J p A n D : V) : Prop :=
  ∀ i h, FiberIndex w I z o J n i h → FibreRequirement p A i h D

def indexedFibreF (w I z o J p A n D : Nat) : F :=
  .all (.all (.imp (fiberIndexF (w+2) (I+2) (z+2) (o+2) (J+2) (n+2) 1 0)
    (fibreRequirementF (p+2) (A+2) 1 0 (D+2))))

theorem indexedFibreS (s : Nat → V) (w I z o J p A n D : Nat) :
    sat (indexedFibreF w I z o J p A n D) s ↔
      IndexedFibre (s w) (s I) (s z) (s o) (s J) (s p) (s A) (s n) (s D) := by
  simp only [indexedFibreF,IndexedFibre,sat,fiberIndexS,fibreRequirementS,push]

def FibreSet (w I z o J p A X n U : V) : Prop :=
  ∀ D, D ∈ U ↔ D ∈ X ∧ IndexedFibre w I z o J p A n D

def fibreSetF (w I z o J p A X n U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (.mem 0 (X+1))
    (indexedFibreF (w+1) (I+1) (z+1) (o+1) (J+1) (p+1) (A+1) (n+1) 0)))

theorem fibreSetS (s : Nat → V) (w I z o J p A X n U : Nat) :
    sat (fibreSetF w I z o J p A X n U) s ↔
      FibreSet (s w) (s I) (s z) (s o) (s J) (s p) (s A) (s X) (s n) (s U) := by
  simp only [fibreSetF,FibreSet,sat,iffS,andS,indexedFibreS,push]

theorem subStep (H : ZF V) (ph : past y k h) (sub' : sub h x)
    (eq : SameWord x r k) : sub h r := by
  intro d dh
  obtain ⟨_,n,nk,b,db⟩ := (ph d).mp dh
  obtain ⟨d',dr,db'⟩ := (eq n b nk).mp ⟨d,sub' d dh,db⟩
  exact (pairEq H db' db) ▸ dr

theorem PhysicalChart.reqOpen (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (tests : RealTests w A) (kw : k ∈ w) (ph : past y k h)
    (dx : D ∈ X) (req : FibreRequirement p A i h D) :
    ∃ l, l ∈ w ∧ ∀ T, T ∈ X → Near w I z o N l D T → FibreRequirement p A i h T := by
  by_cases pos : ∃ x, val p x D ∧ sub h x
  · obtain ⟨x,xd,hx,U,iu,xu⟩ := req pos
    obtain ⟨l,lw,op⟩ := (typed tests iu).2.2.1 x xu
    obtain ⟨n,nw,kn,ln⟩ := jointLength H hw kw lw
    refine ⟨n,nw,?_⟩
    intro T tx nt _
    obtain ⟨r,rt,eq⟩ := (chart.openCylinder H hw num bank xd tx n).mp nt
    exact ⟨r,rt,subStep H ph hx (eq.cut kn),U,iu,op r (typed chart.fn rt).1 (eq.cut ln)⟩
  refine ⟨k,kw,?_⟩
  rintro T _ nt ⟨r,rt,hr⟩
  obtain ⟨x,xd,eq⟩ := (chart.openCylinder H hw num bank rt dx k).mp nt.symm
  exact (pos ⟨x,xd,subStep H ph hr eq⟩).elim

theorem PhysicalChart.reqDense (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (tests : RealTests w A) (iw : i ∈ w) (kw : k ∈ w) (ph : past y k h)
    (dx : D ∈ X) (lw : l ∈ w) :
    ∃ T, T ∈ X ∧ Near w I z o N l D T ∧ FibreRequirement p A i h T := by
  by_cases pos : ∃ x, val p x D ∧ sub h x
  · obtain ⟨x,xd,hx⟩ := pos
    obtain ⟨U,iu⟩ := total tests iw
    obtain ⟨n,nw,kn,ln⟩ := jointLength H hw kw lw
    obtain ⟨r,gr,eq,ru⟩ := (typed tests iu).2.2.2 x n (typed chart.fn xd).1 nw
    obtain ⟨T,rt⟩ := total chart.fn gr
    have tx := (typed chart.fn rt).2
    exact ⟨T,tx,(chart.openCylinder H hw num bank xd tx l).mpr ⟨r,rt,eq.cut ln⟩,
      fun _ => ⟨r,rt,subStep H ph hx (eq.cut kn),U,iu,ru⟩⟩
  obtain ⟨x,xd⟩ := chart.onto H hw num bank D dx
  exact ⟨D,dx,(chart.openCylinder H hw num bank xd dx l).mpr ⟨x,xd,.refl _ _⟩,fun t' => (pos t').elim⟩

end IU4102.Native
