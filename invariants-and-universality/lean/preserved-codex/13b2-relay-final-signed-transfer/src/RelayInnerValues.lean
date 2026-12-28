import RelayThreadWord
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

theorem mapped_subset (m : V.Map f A B) (s : V.sub X A) :
    ∃ r, V.Map r X B ∧ ∀ i, V.mem i X → V.app r i = V.app f i := by
  obtain ⟨r,h⟩ := V.relate X B (V.env f) (fun t => V.atPair (t 2) (t 0) (t 1)) (by int16410)
  have y (i) (l : V.mem i X) : V.atPair r i (V.app f i) :=
    (h.2 _ _ l (m.2 _ (s _ l)).1).mpr (m.2 _ (s _ l)).2
  have eq (i) (l : V.mem i X) : V.app r i = V.app f i := by
    refine V.laws.application _ _ _ (y _ l) ?_
    intro j k
    obtain ⟨_,_,_,n,e⟩ := h.1 _ k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (map_at m ((h.2 _ _ l n).mp k)).symm
  refine ⟨r,⟨?_,?_⟩,eq⟩
  · intro t k
    obtain ⟨_,_,a,b,rfl⟩ := h.1 _ k
    exact ⟨_,a,congrArg (V.ordered _) ((eq _ a).trans (map_at m ((h.2 _ _ a b).mp k))).symm⟩
  intro i l
  rw [eq _ l]
  exact ⟨(m.2 _ (s _ l)).1,y i l⟩

theorem evaluation_inside (p : allSubsets V H) (k : holdsImages V H)
    (u : V.mem U H) (m : Read.Evaluation V U F R g) :
    ∀ x, V.mem x U → V.mem (V.app g x) H := by
  intro x x₀
  by_contra no
  obtain ⟨B,d⟩ := V.cut U (push g (V.env H))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ ¬ V.mem y (s 2)) (by int16410)
  obtain ⟨i,s,min⟩ := BinaryNames.raw_name_minimal m.trans (B := B) (fun _ v => ((d _).mp v).1)
    ⟨x,(d _).mpr ⟨x₀,_,(m.map.2 _ x₀).2,no⟩⟩
  obtain ⟨l,y,r,t⟩ := (d _).mp s
  obtain ⟨S,j⟩ := V.cut U (push F (V.env i)) (fun z => Read.Live V (z 1) (z 2) (z 0))
    (by unfold Read.Live; int16410)
  have sub : V.sub S U := fun _ e => ((j _).mp e).1
  obtain ⟨f,b,a⟩ := mapped_subset m.map sub
  obtain ⟨_,v,q⟩ := k _ _ _ (p _ u _ sub) b (by
    intro x e
    rw [a _ e]
    exact Classical.byContradiction fun n => min _ ((d _).mpr ⟨sub _ e,_,(m.map.2 _ (sub _ e)).2,n⟩)
      (Read.falls ((j _).mp e).2))
  apply t
  apply p _ v
  intro z r'
  rw [←map_at m.map r] at r'
  obtain ⟨x,e,rfl⟩ := (m.rule _ l _).mp r'
  have t₀ := (j _).mpr ⟨Read.stays m.trans l e,e⟩
  rw [←a _ t₀]
  exact q _ t₀

end IU13B2.Dyadic.InternalTree.Loom
