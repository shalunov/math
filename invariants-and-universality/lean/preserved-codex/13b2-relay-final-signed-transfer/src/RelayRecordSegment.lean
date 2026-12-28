import RelayRecordObserve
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

theorem recorded_segment (M : Presentation O) (g : Generic O G)
    (N : Presentation O') (b : Generic O' (segment V G R))
    (c : Cut V M.carrier j R) (o : V.Ordinal j) (k : keepsSlots V G R j)
    (q : Cut V X i Y) (i₀ : V.Ordinal i) (l : V.sub i a) (d : V.Ordinal a)
    (v : ∀ x y, V.mem x i → V.atPair f x y → V.mem y j) (p₀ : early V p i) :
    let e := checkInclusion M g
    let u := checkInclusion N b
    recorded (extension M g) (e.j X) (filterObj M g) (e.j f) (e.j a) (e.j p) ↔
    recorded (extension N b) (u.j Y) (filterObj N b) (u.j f) (u.j i) (u.j p) := by
  intro e u
  let E := extension M g
  have h : Visible e (filterObj M g) G := filter_mem M g
  obtain ⟨H,r⟩ := visible_segment h R
  obtain ⟨ι,_,s,t⟩ := embed_extension N b r
  have z := recorded_image (X := u.j Y) (B := filterObj N b) (f := u.j f)
    ι (ordinal_up u i₀) ((early_image u).mpr p₀)
  change ∀ x, ι.j (u.j x) = e.j x at s
  rw [s,s,s,s,t] at z
  have w : E.sub (e.j i) (e.j a) := by
    intro x x₀
    obtain ⟨y,y₀,rfl⟩ := (e.members _ _).mp x₀
    exact (e.mem _ _).mpr (l _ y₀)
  have obs : observerAgreement E (e.j f) (e.j i) (filterObj M g) H := by
    intro x y m n
    obtain ⟨x₀,y₀,n₀,rfl,rfl⟩ := old_entries e n
    exact observed_segment e h r (to_meets M g).inside c o k (v _ _ ((e.mem _ _).mp m) n₀)
  exact (record_truncate (ordinal_up e i₀) (ordinal_up e d) w (cut_image e q) obs
    ((early_image e).mpr p₀)).trans z

end IU13B2.Dyadic.InternalTree.Loom
