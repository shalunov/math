import IU4102ActionBorel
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

structure BorelPermutation (w X O r : V) : Prop where
  onX : graph r (el X) (el X)
  injective : inj r
  surjective : onto r (el X)
  forward : Borel w O O r
  backward : ∃ g, graph g (el X) (el X) ∧ Borel w O O g ∧ ∀ x y, val g y x ↔ val r x y

theorem FixedDiagram.borelPermutation (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (lad : ladder w a L)
    (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃)
    (per : TreeAction w a L W U)
    (gr : graph r (el X) (el X)) (ir : inj r) (sr : onto r (el X))
    (read : ∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W U x y) :
    BorelPermutation w X O r := by
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  have move {U r : V} (per : TreeAction w a L W U) (gr : graph r (el X) (el X))
      (read : ∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W U x y) :
      ∀ x y, val r x y → DiagramMove w a L W U x y :=
    fun x y xy => ⟨per,(data.raw x).mp (typed gr xy).1,(data.raw y).mp (typed gr xy).2,
      ((read x y).mp xy).2⟩
  obtain ⟨U',inv,rev⟩ := per.inverse H
  obtain ⟨g,gg,_,_,read'⟩ := inv.fullRange H trees data.raw
  refine ⟨gr,ir,sr,(actionFiniteRead H hw ha obs gr (move per gr read)).borel H hw ad,
    g,gg,(actionFiniteRead H hw ha obs gg (move inv gg read')).borel H hw ad,?_⟩
  intro x y
  constructor
  · intro yx
    have a' := move inv gg read' y x yx
    exact (read x y).mpr ⟨(typed gg yx).2,inv.diagramReverse H per (fun i k l => (rev i l k).symm)
      trees a'.source a'.target a'.acts⟩
  · intro xy
    have a' := move per gr read x y xy
    exact (read' y x).mpr ⟨(typed gr xy).2,per.diagramReverse H inv rev trees
      a'.source a'.target a'.acts⟩

theorem FixedDiagram.borelTails (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃)
    (zz : void z) (tr : ∀ l n r, rel L l n r → TripleRank w a z r)
    (ua : u ∈ a) (dj : val B D J) (dj' : val B D' J')
    (s : SimplePrefix E J u) (t : SimplePrefix E J' u) (same : meet R u D D') :
    ∃ U r, TreeAction w a L W U ∧ BorelPermutation w X O r ∧
      (∀ i k l d, i ∉ u → rel U i k l → FreeSlot a L W i k d → FreeSlot a L W i l d) ∧
      (∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W U x y) ∧
      ∀ x y, val r x y → meet R a x y ∧ (RawBelow D x u ↔ RawBelow D' y u) := by
  obtain ⟨_,U,r,_,_,per,_,keep,gr,ir,sr,read,carry⟩ :=
    data.tailBijection H hw ha lad tw zz tr ua dj dj' s t same
  exact ⟨U,r,per,data.borelPermutation H hw ad ha lad obs per gr ir sr read,keep,read,carry⟩


end IU4102.Native
