import RelayPressFamily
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

open IU13B1.Reflection

structure ActualRows (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (R Y : V.obj) (F : (extension M g).obj) : Prop where
  cuts : CutsAt V P R
  slot : V.Product V.omega P Y
  rows : Appearing (extension M g) ((checkInclusion M g).j (V.power Y))
    ((checkInclusion M g).j R) (filterObj M g) F

theorem actual_rows (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :
    ∃ R Y F, ActualRows sys M g R Y F := by
  obtain ⟨R,r⟩ := cuts_at V P
  obtain ⟨Y,t⟩ := V.cartesian V.omega P
  obtain ⟨F,d⟩ := appearing_family (extension M g) ((checkInclusion M g).j (V.power Y))
    ((checkInclusion M g).j R) (filterObj M g)
  exact ⟨R,Y,F,r,t,d⟩

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.at_cut (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (Cross.segment V G Q))
    (j : Inclusion (extension N h) (extension M₁ g₁))
    (k : ∀ z, j.j ((checkInclusion N h).j z) = (checkInclusion M₁ g₁).j z) :
    (extension M₁ g₁).app D₁ ((checkInclusion M₁ g₁).j a) = j.j (C (extension N h)) := by
  have l := ((checkInclusion M₁ g₁).mem _ _).mpr i
  rw [full_omega_two sys hc M₁ g₁] at l
  exact (extension M₁ g₁).laws.ext _ _ (fun x => (t.rows.law _ l _).trans
    (stage_image sys.iter.orderOn M₁ g₁ t.cuts t.slot i c N h j k x))

theorem ActualRows.small (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V) :
    let E := extension M₁ g₁
    ∀ a, E.mem a E.omegaTwo → E.AtMost (E.app D₁ a) E.omegaOne := by
  intro E a i
  have l : (checkInclusion M₁ g₁).j V.omegaTwo = E.omegaTwo := full_omega_two sys hc M₁ g₁
  rw [←l] at i
  obtain ⟨x,u,rfl⟩ := ((checkInclusion M₁ g₁).members _ _).mp i
  obtain ⟨Q,c⟩ := cut_exists V P x
  have h := segment_generic sys.iter u c g₁
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨j,k,_⟩ := segment_inclusion M₁ g₁ N h
  rw [t.at_cut hc u c N h j k,← full_omega_one sys M₁ g₁,← k,omega_one sys (.inl u) c N h]
  exact lift_bound j (small_of_equinum (cut_CH sys hc u c N h))

end IU13B2.Dyadic.InternalTree.Loom
