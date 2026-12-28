import RelayFaceTrace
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

theorem face_reveals (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) {X : (s.world g).obj}
    (w : Residual V R a (segment V G Q) (checkInclusion s.site (s.before g)) X)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W) :
    let K := s.world g
    let Z := imageFilter (checkInclusion s.site (s.before g)) (segment V G R)
    reveals K Z (s.active g W) ∧ reveals K (s.active g W) Z := by
  intro K Z
  obtain ⟨B⟩ := triple_presentation W
  obtain ⟨r,u⟩ := exposed_graph K X B.carrier ((checkInclusion s.site (s.before g)).j a) (filterObj s.site (s.before g))
  obtain ⟨p,q⟩ := face_trace s g w W tab B
  exact ⟨reveals_up u (fun _ h => ((p _).mp h).1) q,reveals_of_rows u p⟩

theorem root_reveals [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (z : Generic (tripleOrder W) I) :
    reveals V I (rootPull V Q₀ R₀ I) ∧ reveals V (rootPull V Q₀ R₀ I) I := by
  obtain ⟨B⟩ := triple_presentation W
  obtain ⟨D,r⟩ := root_rel V Q₀ R₀ B.carrier
  refine ⟨reveals_of_rows r ?_,fun {_} e _ w => root_visible s m z e w⟩
  intro p
  exact ⟨fun h => ⟨h.1,fun _ _ i => h.2 _ i⟩,fun ⟨j,k⟩ =>
    ⟨j,fun x t => k _ ((B.valid x).mpr ((root_table s m W).2.1 _ _ j t)) t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
