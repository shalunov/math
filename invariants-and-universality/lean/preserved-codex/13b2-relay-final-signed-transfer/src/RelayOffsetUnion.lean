import RelayOffsetLaw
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

structure OffsetGraph (V : ZFCModel.{0}) (a f : V.obj) : Prop where
  total : ∀ g, offsetRows V a V.omegaTwo g → ∀ i y, V.atPair g i y → V.atPair f i y
  good : offsetRows V a V.omegaTwo f

theorem offset_union (V : ZFCModel.{0}) (a : V.obj) : ∃ f, OffsetGraph V a f := by
  obtain ⟨f,b⟩ := V.relate V.omegaTwo V.omegaTwo (push a (V.env V.omegaTwo))
    (fun s => ∃ g, offsetRows V (s 2) (s 3) g ∧ V.atPair g (s 0) (s 1))
    (by unfold offsetRows; int16410)
  change V.Rel V.omegaTwo V.omegaTwo f (fun i y => ∃ g, offsetRows V a V.omegaTwo g ∧ V.atPair g i y) at b
  have all (g) (t : offsetRows V a V.omegaTwo g) (i y) (l : V.atPair g i y) : V.atPair f i y :=
    (b.2 _ _ (t _ _ l).1 (t _ _ l).2.1).mpr ⟨g,t,l⟩
  have get (i y) (l : V.atPair f i y) : ∃ g, offsetRows V a V.omegaTwo g ∧ V.atPair g i y := by
    obtain ⟨_,_,x,z,e⟩ := b.1 _ l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (b.2 _ _ x z).mp l
  refine ⟨f,all,?_⟩
  intro i y h
  obtain ⟨g,t,l⟩ := get i y h
  obtain ⟨i₀,y₀,p,r⟩ := t i y l
  refine ⟨i₀,y₀,?_,fun z => (r z).trans (or_congr Iff.rfl ?_)⟩
  · intro x k
    obtain ⟨u,v⟩ := p _ k
    exact ⟨u,all _ t _ _ v⟩
  refine exists_congr fun x => and_congr_right fun k => ⟨all _ t _ _,?_⟩
  intro d
  obtain ⟨q,c,n⟩ := get x z d
  obtain ⟨u,v⟩ := p _ k
  exact offset_agree t c v n ▸ v

theorem OffsetGraph.app (t : OffsetGraph V a f) (m : V.atPair f i y) : V.app f i = y :=
  V.laws.application _ _ _ m (fun _ k => offset_agree t.good t.good k m)

theorem OffsetGraph.earlier (t : OffsetGraph V a f) 
    (h : ∀ x, V.mem x i → ∃ y, V.atPair f x y) :
    ∃ g, V.Map g i V.omegaTwo ∧ ∀ x, V.mem x i → V.atPair f x (V.app g x) := by
  obtain ⟨g,r⟩ := V.relate i V.omegaTwo (V.env f) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel i V.omegaTwo g (V.atPair f) at r
  have back (x y) (s : V.atPair g x y) : V.atPair f x y := by
    obtain ⟨_,_,m,n,e⟩ := r.1 _ s
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (r.2 _ _ m n).mp s
  have eq (x y) (s : V.atPair g x y) : V.app g x = y :=
    V.laws.application _ _ _ s fun _ k => offset_agree t.good t.good (back _ _ k) (back _ _ s)
  have u (x) (k : V.mem x i) : V.mem (V.app g x) V.omegaTwo ∧ V.atPair g x (V.app g x) := by
    obtain ⟨y,l⟩ := h _ k
    have j := (t.good _ _ l).2.1
    have z := (r.2 _ _ k j).mpr l
    rw [eq _ _ z]
    exact ⟨j,z⟩
  refine ⟨g,⟨?_,u⟩,fun _ v => back _ _ (u _ v).2⟩
  intro y z
  obtain ⟨x,v,m,n,rfl⟩ := r.1 y z
  exact ⟨x,m,congrArg (V.ordered x) (eq _ _ z).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
