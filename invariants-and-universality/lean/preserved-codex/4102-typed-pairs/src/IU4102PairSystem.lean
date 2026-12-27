import IU4102OrbitWindows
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
variable {priv₀ priv₁ local₀ local₁ : Prop}

def PairSystem (w a L W X O R B E k : V) (priv₀ priv₁ local₀ local₁ : Prop) : Prop :=
  ∃ i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ T T' Z,
    succ k i ∧ succ i j ∧
    PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀ ∧
    PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁ ∧
    RawPairSpace X T (TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁) ∧
    RawPairSpace X T' (fun D D' => RawBelow D D' k) ∧
    (∀ z, z ∈ Z → ∃ U₀ U₁, pair z U₀ U₁) ∧
    (∀ U₀ U₁, val Z U₀ U₁ ↔ JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁) ∧
    (∃ U, val Z U U) ∧
    (∃ x y J J' S S', val T x y ∧ val B x J ∧ val B y J' ∧
      SimplePrefix E J k ∧ val x k S ∧ val y k S' ∧ inj S ∧ inj S' ∧
      (∀ m n, SameNode E J J' k m n ↔ SharedIndex c₀ c₁ m n) ∧
      FirstSplit X R k x y ∧
      (StrictAt X R B E k x y ↔ ¬ priv₀) ∧ (StrictAt X R B E k y x ↔ ¬ priv₁) ∧
      (ForkAt X R B E k x y ↔ priv₀ ∧ priv₁)) ∧
    ∀ U₀ U₁, val Z U₀ U₁ → ∃ r s,
      BorelPermutation w X O r ∧ BorelPermutation w X O s ∧
      (∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W U₀ x y) ∧
      (∀ x y, val s x y ↔ x ∈ X ∧ MovedDiagram w a L W U₁ x y) ∧
      ∀ x y u v, val r x u → val s y v →
        meet R a x u ∧ meet R a y v ∧ (val T x y ↔ val T u v) ∧ (val T' x y ↔ val T' u v)

theorem FixedDiagram.pairSystem (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃) (ka : k ∈ a)
    (priv₀ priv₁ local₀ local₁ : Prop) (split : priv₀ ∨ priv₁) :
    PairSystem w a L W X O R B E k priv₀ priv₁ local₀ local₁ := by
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  obtain ⟨i,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,T,T',ki,ij,_,left,right,space,ind⟩ :=
    trees.pairSpaces H ad X k priv₀ priv₁ local₀ local₁ split
  obtain ⟨Z,valid,banks⟩ := jointSpace H w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
  obtain ⟨U,id'⟩ := jointIdentity H w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
  obtain ⟨x,y,J,J',S,S',xx,yx,xj,yj,tp,rest⟩ :=
    data.typedWitness H hw ha lad tw ad ka ki ij left right split
  refine ⟨i,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,T,T',Z,ki,ij,left,right,space,ind,valid,banks,
    ⟨U,(banks U U).mpr id'⟩,⟨x,y,J,J',S,S',(space.2 x y).mpr ⟨xx,yx,tp⟩,xj,yj,rest⟩,?_⟩
  intro U₀ U₁ us
  have joint := (banks U₀ U₁).mp us
  obtain ⟨r,gr,ir,sr,rr,mr⟩ := data.reindex H hw ha lad tw joint.left
  obtain ⟨s,gs,is',ss,rs,ms⟩ := data.reindex H hw ha lad tw joint.right
  refine ⟨r,s,data.borelPermutation H hw ad ha lad obs joint.left gr ir sr rr,
    data.borelPermutation H hw ad ha lad obs joint.right gs is' ss rs,rr,rs,?_⟩
  intro x y u v xu yv
  obtain ⟨dx,du⟩ := typed gr xu
  obtain ⟨dy,dv⟩ := typed gs yv
  have l : DiagramMove w a L W U₀ x u :=
    ⟨joint.left,(data.raw x).mp dx,(data.raw u).mp du,((rr x u).mp xu).2⟩
  have h' : DiagramMove w a L W U₁ y v :=
    ⟨joint.right,(data.raw y).mp dy,(data.raw v).mp dv,((rs y v).mp yv).2⟩
  have exact' := joint.exactRange H trees ka ki ij left right l h'
  refine ⟨mr x u xu,ms y v yv,?_,?_⟩
  · exact ⟨fun xy => (space.2 u v).mpr ⟨du,dv,exact'.mp ((space.2 x y).mp xy).2.2⟩,
      fun uv => (space.2 x y).mpr ⟨dx,dy,exact'.mpr ((space.2 u v).mp uv).2.2⟩⟩
  obtain ⟨U₂,U₃,inv,rev,rev'⟩ := joint.inverse H
  have back : DiagramMove w a L W U₂ u x :=
    ⟨inv.left,l.target,l.source,joint.left.diagramReverse H inv.left rev trees l.source l.target l.acts⟩
  have back' : DiagramMove w a L W U₃ v y :=
    ⟨inv.right,h'.target,h'.source,joint.right.diagramReverse H inv.right rev' trees
      h'.source h'.target h'.acts⟩
  exact ⟨fun xy => (ind.2 u v).mpr ⟨du,dv,
    l.below H trees h' ka joint.prefixBank ((ind.2 x y).mp xy).2.2⟩,
    fun uv => (ind.2 x y).mpr ⟨dx,dy,
      back.below H trees back' ka inv.prefixBank ((ind.2 u v).mp uv).2.2⟩⟩


end IU4102.Native
