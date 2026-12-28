import IU13BBeyondStart

namespace IU13B1.Beyond
open IU13B1.Stretch IU13B1.BranchLift
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


open IU13B1.Motion IU13B1.Sparse IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}
variable {P₁ Q₁ A₁ I₁ R₁ L₁ π₁ τ₁ j₁ d₁ : (s₀.world g).obj}
  (o₀ : Desk A₀ T₀ I₁ P₁ Q₁ S₀) (m₀ : Frame A₀ P₁ Q₁ R₁ L₁)
  (m : Mounted s₀ X Y U H)
  (d' : Decoded (s₀.world g) yes θ a₁ x₀ z₁ T₀ C' E₀ r₀ D₀ f₀ U₀ y₀ t₀)
  (pr : Stretch.Projection (s₀.world g) C' E₀ R₁ L₁ j₁)
  (cp : Stretch.Closed (s₀.world g) T₀ C' E₀ R₁ L₁ j₁)
  (rs : (s₀.world g).mem R₁ T₀) (ls : (s₀.world g).mem L₁ T₀)
  (entry : FromRoot (s₀.world g) C' j₁ f₀)
  (rd : Motion.Matrix (s₀.world g) C' d₁ π₁ τ₁ y₀)
  (dom : (s₀.world g).Map d₁ (s₀.world g).omega A₁)
  (rx : real (s₀.world g) x₀) (ry : real (s₀.world g) z₁)
  (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₁)

include d' pr cp rs entry rd dom rx ry graph in
theorem transport
    (z : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k) v)) Z₀)
    (vis : Visible (checkInclusion (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)) z)
      (z.name F₀) Z₁)
    (ind : Induced (s₀.world g) T₀ R₁ L₁ Z₁) (it : (s₀.world g).app j₁ t₀ ∈ Z₁)
    (back : ∀ c ∈ Z₁, ∃ p u, V.mem p R ∧ (checkInclusion s₀.site (s₀.before g)).j p ∈ Z₀ ∧
      V.atPair p a u ∧ (s₀.before g).name u = c) :
    let K := s₀.world g
    let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
    ∃ W Z, Visible (checkInclusion B z) (z.name W) Z ∧
      Induced K T₀ C' E₀ Z ∧ t₀ ∈ Z ∧ Stretch.Image K L₁ j₁ Z Z₁ ∧
      Ask B z yes (translated B W r₀) (translated B W D₀) f₁
        (translated B W U₀) (translated B W y₀) x₀ z₁ ∧
      real (extension B z) (z.name (translated B W y₀)) ∧
      ∀ n, K.mem n K.omega → (z.mem (check B z n) (z.name (translated B W y₀)) ↔
        Scan K π₁ τ₁ (Stream K d₁ Z) n) := by
  intro K B
  obtain ⟨J',Z,vis',ind',tm,img,⟨h,_,sgn⟩,⟨c,b,a₂,l⟩,bits⟩ :=
    Stretch.read pr ind cp d' entry rd dom (d'.1 _ rs) vis it
  obtain ⟨p,u,t,j,w₁,r⟩ := back _ a₂
  have xy := (graph z _ _ rx ry).mpr ⟨_,j,(slot_iff s₀ g p _ _).mpr ⟨t,_,_,_,w₁,r,l⟩⟩
  obtain ⟨W,rfl⟩ := as_name z J'
  refine ⟨W,Z,vis',ind',tm,img,?_⟩
  unfold Ask
  simp only [name_translated B z]
  exact ⟨⟨h,xy,sgn⟩,bits⟩

end IU13B1.Beyond
