import RelayInternalExtensional
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem readback_diagram (w : wellFoundedDiagram V π r) (m : V.mem r (C V))
    (e : congruentRows V π r) : ∃ Y d, Count V Y ∧ Diagram V π Y d r := by
  obtain ⟨T,d,h,b⟩ := w.segment
  change readsDown V π r d at b
  obtain ⟨Y,k⟩ := V.cut T (push V.omega (V.env d))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by int16410)
  change ∀ x, V.mem x Y ↔ V.mem x T ∧ ∃ i, V.mem i V.omega ∧ V.atPair d i x at k
  have g : V.Map d V.omega Y := ⟨h.1,fun i a =>
    ⟨(k _).mpr ⟨(h.2 i a).1,i,a,(h.2 _ a).2⟩,(h.2 i a).2⟩⟩
  have q : V.Onto d V.omega Y := by
    intro x j
    obtain ⟨_,i,a,l⟩ := (k x).mp j
    exact ⟨i,a,map_at h l⟩
  refine ⟨Y,d,size_of_range g q,?_,g,q,m,fun i j u v =>
    ⟨b.forward h u v,b.backward h e u v⟩⟩
  intro x j y l
  obtain ⟨i,a,rfl⟩ := q _ j
  obtain ⟨t,u,_,v⟩ := (b _ a _).mp l
  exact (pair_domain g v).2

theorem exact_diagram (V : ZFCModel.{0}) (π r : V.obj) :
    (V.mem r (C V) ∧ congruentRows V π r ∧ wellFoundedDiagram V π r) ↔
      ∃ Y d, Count V Y ∧ Diagram V π Y d r := by
  constructor
  · exact fun p => readback_diagram p.2.2 p.1 p.2.1
  rintro ⟨_,_,_,h⟩
  exact ⟨h.encoding,h.congruent,h.wellFounded⟩

theorem Diagram.unique (b : Diagram V π Y d r) (c : Diagram V π U f r) :
    d = f ∧ Y = U := by
  obtain ⟨D,h⟩ := V.cut Y (push d (push f (V.env V.omega)))
    (fun s => ∃ i z, V.mem i (s 3) ∧ V.atPair (s 1) i (s 0) ∧ V.atPair (s 2) i z ∧
      s 0 ≠ z) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x Y ∧
    ∃ i z, V.mem i V.omega ∧ V.atPair d i x ∧ V.atPair f i z ∧ x ≠ z at h
  have a (i) (k : V.mem i V.omega) : V.app d i = V.app f i := by
    by_contra q
    have n := (h _).mpr ⟨(b.list.2 _ k).1,_,_,k,(b.list.2 _ k).2,(c.list.2 _ k).2,q⟩
    obtain ⟨x,w,p⟩ := V.laws.foundation D (fun t => V.laws.empty_spec _ (t ▸ n))
    obtain ⟨l,j,z,m,u,v,o⟩ := (h x).mp w
    have eq (t) (s : V.mem t V.omega) (g : Bit V π r t j) : V.app d t = V.app f t := by
      have g₀ := (b.bit _ _ s m).mp g
      rw [map_at b.list u] at g₀
      exact Classical.byContradiction fun e =>
        p _ g₀ ((h _).mpr ⟨(b.list.2 _ s).1,_,_,s,(b.list.2 _ s).2,(c.list.2 _ s).2,e⟩)
    apply o
    rw [←map_at b.list u,←map_at c.list v]
    apply V.laws.ext
    intro y
    constructor
    · intro e
      obtain ⟨t,s,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ m).1 _ e)
      have g := (b.bit _ _ s m).mpr e
      rw [eq _ s g]
      exact (c.bit _ _ s m).mp g
    intro e
    obtain ⟨t,s,rfl⟩ := c.onto _ (c.transitive _ (c.list.2 _ m).1 _ e)
    have g := (c.bit _ _ s m).mpr e
    rw [←eq _ s g]
    exact (b.bit _ _ s m).mp g
  have sub (x) (m : V.mem x Y) : V.mem x U := by
    obtain ⟨i,k,rfl⟩ := b.onto _ m
    rw [a i k]
    exact (c.list.2 _ k).1
  have rev (x) (m : V.mem x U) : V.mem x Y := by
    obtain ⟨i,k,rfl⟩ := c.onto _ m
    rw [←a i k]
    exact (b.list.2 _ k).1
  refine ⟨?_,V.laws.ext Y U fun x => ⟨sub x,rev x⟩⟩
  apply V.laws.ext
  intro z
  constructor
  · intro e
    obtain ⟨i,k,rfl⟩ := b.list.1 _ e
    rw [a i k]
    exact (c.list.2 _ k).2
  intro e
  obtain ⟨i,k,rfl⟩ := c.list.1 _ e
  rw [←a i k]
  exact (b.list.2 _ k).2

end IU13B2.Dyadic.InternalTree.Loom
