import RelayOneName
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

theorem Reindex.follows (w : Reindex V P L k χ H A U f D forms)
    (s : Cross.Stage V P L T D₀ Q R a) (a₀ : V.mem a A)
    (h : LocalFilter V (V.app f Q) (V.app f L) U I) (v : Visible e G₀ I)
    (p₀ : V.mem p A) (p₁ : V.mem p R)
    {F : Set E.obj} (g : coversTargets V A R L p (exposed V A R a (pullLocal V A f I) e G₀ f F)) :
    let G := pullLocal V A f I
    let J := raisedFilter V A R L a G E (localValue e G₀ f) F
    followsAt V A U f Q R L p G J ∧
    segment V (ownFilter V A f J) (V.app f Q) = I := by
  intro G J
  have i := local_view w.pick w.high s a₀ w.prod h v
  have y := (w.pick.1.cuts _ _ (w.basic.2.2.2.1 _ s.here a₀) s.right).1
  have n : ∀ φ ∈ asks ciForkSet, φ ∈ forms :=
    fun _ u => w.old _ (List.mem_append_right _ (List.mem_append_left _ u))
  have c := w.pick.1.c
  have o := w.pick.1.oldOrder
  have u : LocalFilter V R L A J := envelope_local c w.high n y o (cut_order s.it.orderOn s.right)
    (fun _ m => ⟨m.1,m.2.1⟩) g.1 g.2.1
  have q : p ∈ J := ⟨p₀,p₁,g.2.2⟩
  have ep : segment V J Q = Reading.Trace V A G := i.exact_prefix n y g.1 (by
    rintro _ ⟨_,k,_,_,p₁,_,m₁,_,h₁,_⟩
    exact ⟨k,_,p₁,h₁,m₁⟩)
  have e₀ : segment V (ownFilter V A f J) (V.app f Q) = ownFilter V A f G := by
    rw [← projected_own c (w.pick.1.cuts _ _ a₀ s.left).1,ep]
    ext x
    exact ⟨fun ⟨_,t,k,u⟩ => ⟨_,t,k.2,u⟩,fun ⟨_,t,k,u⟩ => ⟨_,t,⟨t,k⟩,u⟩⟩
  have eq : Reading.Trace V A J = J := Set.ext fun _ =>
    ⟨fun m => m.2,fun m => ⟨(u.inside _ m).1,m⟩⟩
  exact ⟨⟨u,ep,q,(own_local c w.high.transitive w.pick.1.dense y o).mpr (eq.symm ▸ u),e₀,
    (own_iff c p₀).mpr q⟩,e₀.trans (pulled_filter c h)⟩

end IU13B2.Dyadic.InternalTree.Loom
