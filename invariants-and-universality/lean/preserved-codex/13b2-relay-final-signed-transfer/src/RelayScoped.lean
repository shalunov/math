import RelayTransport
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

theorem active_scoped (e : Inclusion V E)
    {val : V.obj → W₀.obj} {F : Set W₀.obj}
    (v : InternalTrace e A G) (n : InternalTrace e A {i | val i ∈ F}) (R a : V.obj) :
    InternalTrace e A {p | activePoint V A R a G W₀ val F p} := by
  obtain ⟨B,b⟩ := v
  obtain ⟨Y,y⟩ := n
  obtain ⟨Z,z⟩ := E.cut (e.j A) (push (e.j A) (push B (push Y (push (e.j R) (E.env (e.j a))))))
    (fun r => E.mem (r 0) (r 4) ∧ ∃ x i, E.mem x (r 1) ∧ E.mem i (r 1) ∧
      Bank13B2.Prefix E (r 0) (r 5) x ∧ E.atPair (r 0) (r 5) i ∧ E.mem x (r 2) ∧ E.mem i (r 3))
    (by unfold Bank13B2.Prefix; int16410)
  refine ⟨_,fun p m => (z _).trans ?_⟩
  constructor
  · rintro ⟨_,k,x,i,h,g,r,t,d,l⟩
    obtain ⟨_,xp,rfl⟩ := (e.members _ _).mp h
    obtain ⟨_,ip,rfl⟩ := (e.members _ _).mp g
    exact ⟨m,(e.mem _ _).mp k,_,_,xp,ip,(active_prefix_image e).mp r,(e.graph _ _ _).mp t,
      (b _ xp).mp d,(y _ ip).mp l⟩
  rintro ⟨_,k,_,_,xp,ip,r,t,d,l⟩
  exact ⟨(e.mem _ _).mpr m,(e.mem _ _).mpr k,_,_,(e.mem _ _).mpr xp,(e.mem _ _).mpr ip,
    (active_prefix_image e).mpr r,(e.graph _ _ _).mpr t,(b _ xp).mpr d,(y _ ip).mpr l⟩

theorem envelope_scoped (v : InternalTrace e A I) (y : ∀ p ∈ I, V.mem p A) (R L : V.obj) :
    InternalTrace e A (envelope V A R L I) := by
  obtain ⟨B,b⟩ := v
  obtain ⟨Z,z⟩ := E.cut (e.j A) (push (e.j A) (push B (push (e.j R) (E.env (e.j L)))))
    (fun r => E.mem (r 0) (r 3) ∧ ∃ q, E.mem q (r 1) ∧ E.mem q (r 2) ∧ E.atPair (r 4) q (r 0))
    (by int16410)
  refine ⟨_,fun p m => (z _).trans ?_⟩
  constructor
  · rintro ⟨_,k,x,h,g,r⟩
    obtain ⟨_,xp,rfl⟩ := (e.members _ _).mp h
    exact ⟨m,(e.mem _ _).mp k,_,(b _ xp).mp g,(e.graph _ _ _).mp r⟩
  rintro ⟨_,k,_,xp,r⟩
  exact ⟨(e.mem _ _).mpr m,(e.mem _ _).mpr k,_,(e.mem _ _).mpr (y _ xp),
    (b _ (y _ xp)).mpr xp,(e.graph _ _ _).mpr r⟩

end IU13B2.Dyadic.InternalTree.Loom
