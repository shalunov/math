import RelayLineOpen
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

theorem lineEmpty (V : ZFCModel.{0}) : V.mem V.empty (C V) :=
  (V.laws.power_spec _ _).mpr fun _ m => (V.laws.empty_spec _ m).elim

theorem lineFull (V : ZFCModel.{0}) : V.mem V.omega (C V) :=
  (V.laws.power_spec _ _).mpr (refl _)

theorem binaryInterval.leftEnd (h : binaryInterval V X b) : V.app b V.empty = V.empty := by
  rcases h.rule _ (lineEmpty V) with t|⟨i,m,_,_,_,g⟩
  · exact t
  exact (V.laws.empty_spec _ (g _ (V.laws.infinity.1.2 _ m) (end_mem _ i)).1).elim

theorem binaryInterval.rightEnd (h : binaryInterval V X b) : V.app b V.omega = V.omega := by
  rcases h.rule _ (lineFull V) with t|⟨_,m,_,q,_⟩
  · exact t
  exact (q m).elim

theorem lineModel.inside (h : lineModel V X b Y) (a : V.mem x (C V)) :
    V.mem (V.app b x) Y ↔ x ≠ V.empty ∧ x ≠ V.omega := by
  rw [h.2,and_iff_right (h.1.map.2 _ a).1]
  constructor
  · exact fun t => ⟨fun q => t.1 ((congrArg (V.app b) q).trans h.1.leftEnd),
      fun q => t.2 ((congrArg (V.app b) q).trans h.1.rightEnd)⟩
  rintro ⟨l,r⟩
  rcases h.1.rule _ a with t|⟨i,m,_,_,z,w⟩
  · rw [t]
    exact ⟨l,r⟩
  have q := V.laws.infinity.1.2 _ m
  exact ⟨fun e => V.laws.empty_spec _ (e ▸ z),fun e => (w _ q (end_mem _ i)).2 (e.symm ▸ q)⟩

theorem localOpen.inter {P Q : V.obj → Prop} (p : localOpen V P) (q : localOpen V Q) :
    localOpen V (fun x => P x ∧ Q x) := by
  rintro x a ⟨t,r⟩
  obtain ⟨i,m,g⟩ := p _ a t
  obtain ⟨j,n,f⟩ := q _ a r
  obtain ⟨k,b,c,d⟩ := InternalTree.larger m n
  exact ⟨k,b,fun _ e h => ⟨g _ e (InternalTree.shrink h c),f _ e (InternalTree.shrink h d)⟩⟩

theorem localOpen.away (a : V.mem y (C V)) : localOpen V (fun x => x ≠ y) := by
  intro x m p
  obtain ⟨_,r,q⟩ := distinguish m a
  exact ⟨_,r,fun _ _ e t => p (q (t ▸ e))⟩

theorem lineModel.open_all (h : lineModel V X b Y) : lineOpen V Y b Y := by
  refine ⟨refl _,?_⟩
  intro x m p
  obtain ⟨k,d,w⟩ := (localOpen.away (lineEmpty V)).inter (localOpen.away (lineFull V))
    _ m ((h.inside m).mp p)
  exact ⟨k,d,fun _ t e => (h.inside t).mpr (w _ t e)⟩

theorem lineModel.open_if (h : lineModel V X b Y) {P : V.obj → Prop} (w : localOpen V P)
    (t : ∀ u, V.mem u A ↔ V.mem u Y ∧ ∀ z, V.mem z (C V) → V.app b z = u → P z) :
    lineOpen V Y b A := by
  refine ⟨fun _ a => ((t _).mp a).1,?_⟩
  intro x m p
  obtain ⟨k,d,r⟩ := h.open_all.2.inter (h.1.saturate w) _ m ((t _).mp p)
  exact ⟨k,d,fun _ q e => (t _).mpr (r _ q e)⟩

end IU13B2.Dyadic.InternalTree.Loom
