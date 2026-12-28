import RelayOffsetExtend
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

structure Offset (V : ZFCModel.{0}) (a f : V.obj) : Prop where
  start : V.mem a V.omegaTwo
  map : V.Map f V.omegaTwo V.omegaTwo
  row : ∀ i, V.mem i V.omegaTwo → ∀ z, V.mem z (V.app f i) ↔
    V.mem z a ∨ ∃ k, V.mem k i ∧ V.app f k = z

theorem offset_map (m : V.mem a V.omegaTwo) : ∃ f, Offset V a f := by
  obtain ⟨F,t⟩ := offset_union V a
  obtain ⟨f,d,u⟩ := t.earlier (t.whole m)
  refine ⟨f,m,d,?_⟩
  intro i j z
  refine ((t.good _ _ (u _ j)).2.2.2 z).trans (or_congr Iff.rfl ?_)
  refine exists_congr fun k => and_congr_right fun h => ?_
  have r := u _ (V.laws.omegaTwo_spec.1.1.1 _ j _ h)
  exact ⟨fun e => offset_agree t.good t.good r e,fun e => e ▸ r⟩

theorem Offset.strict (d : Offset V a f) (j : V.mem i V.omegaTwo) (h : V.mem k i) :
    V.mem (V.app f k) (V.app f i) := (d.row _ j _).mpr (.inr ⟨k,h,rfl⟩)

theorem Offset.lower (d : Offset V a f) (j : V.mem i V.omegaTwo) : V.sub i (V.app f i) := by
  by_contra n
  obtain ⟨B,r⟩ := V.cut V.omegaTwo (V.env f) (fun s =>
    ∃ y, V.atPair (s 1) (s 0) y ∧ ¬ V.sub (s 0) y) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x V.omegaTwo ∧ ∃ y, V.atPair f x y ∧ ¬ V.sub x y at r
  have miss := (r _).mpr ⟨j,_,(d.map.2 _ j).2,n⟩
  obtain ⟨x,u,h⟩ := V.laws.foundation B (fun e => V.laws.empty_spec i (e ▸ miss))
  obtain ⟨l,y,q,t⟩ := (r _).mp u
  rw [← map_at d.map q] at t
  apply t
  intro k k₀
  have o := V.laws.omegaTwo_spec.1.1
  have k₁ := o.1 _ l _ k₀
  have s : V.sub k (V.app f k) := Classical.byContradiction fun b =>
    h _ k₀ ((r _).mpr ⟨k₁,_,(d.map.2 _ k₁).2,b⟩)
  have w := d.strict l k₀
  rcases ord_compare (ord_mem o k₁) (ord_mem o (d.map.2 _ k₁).1) with z|z
  · exact V.laws.ext k _ (fun _ => ⟨s _,z _⟩) ▸ w
  exact o.2.1 _ (d.map.2 _ l).1 _ w _ z

end IU13B2.Dyadic.InternalTree.Loom
