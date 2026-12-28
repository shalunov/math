import IU13BBranchRead

namespace IU13B1.BranchLift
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

variable {P₁ Q₁ A₁ I₁ R₁ : (s₀.world g).obj}
  (o₀ : Desk A₀ T₀ I₁ P₁ Q₁ S₀) (m₀ : Frame A₀ P₁ Q₁ C' E₀)
  (m : Mounted s₀ X Y U H)
  (d' : Decoded (s₀.world g) yes θ a₁ x₀ z₁ T₀ C' E₀ r₀ D₀ f₀ U₀ y₀ t₀)

variable {π₁ τ₁ j₁ d₁ : (s₀.world g).obj}
  (entry : Entries (s₀.world g) C' f₀)
  (rd : Motion.Matrix (s₀.world g) C' d₁ π₁ τ₁ y₀)
  (dom : (s₀.world g).Map d₁ (s₀.world g).omega A₁)
  (rx : real (s₀.world g) x₀) (ry : real (s₀.world g) z₁)
  (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f₁)


include i d₀ o₀ m₀ m d' entry rd dom rx ry graph

/-- One decoded triple stage over the intermediate model. The signed
answer, original graph and every output bit use the same lifted generic. -/
theorem actual [Countable V.obj] :
    let K := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
    ∃ ρ F p, Represents B C' ρ F ∧ K.mem p Y₀ ∧
      (∀ {Z}, ∀ z : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v)) Z,
       p ∈ Z →
       let I := Pull K C' ρ Z
       Induced K T₀ C' E₀ I ∧ t₀ ∈ I ∧
       (∃ Y, Generic (tripleOrder A₀) Y ∧ I = Motion.View K C' Y) ∧
       Ask B z yes (translated B F r₀) (translated B F D₀) f₁
         (translated B F U₀) (translated B F y₀) x₀ z₁ ∧
       real (extension B z) (z.name (translated B F y₀)) ∧
       ∀ n, K.mem n K.omega → (z.mem (check B z n) (z.name (translated B F y₀)) ↔
         Scan K π₁ τ₁ (Stream K d₁ I) n)) ∧
      AtFull s₀ g k d₀ i yes (translated B F r₀) (translated B F D₀) f₁
        (translated B F U₀) (translated B F y₀) x₀ z₁ := by
  intro K e B
  obtain ⟨η,p,a₀,u⟩ := capture s₀ g A₀ k d₀ i v o₀ m₀ m d'
  obtain ⟨F,h⟩ := represents B C' η
  refine ⟨η,F,p,h,a₀,?_,?_⟩
  · intro Z z l I
    obtain ⟨a₂,j,b₂,c₂⟩ := u z l
    exact ⟨a₂,j,c₂,correct s₀ g k v d' entry rd dom rx ry graph z (h z) a₂ j b₂⟩
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨Z,z,j⟩ := generate (internalOrder (tail_order e (cut_order s₀.it.orderOn k) v))
    (p := p) a₀
  obtain ⟨a₂,t,b₂,_⟩ := u z j
  exact (at_full s₀ g k d₀ i v _ _ _ _ _ _ _ _).mp ((can_iff B _ _ _ _ _ _ _ _).mpr
    ⟨Z,z,(correct s₀ g k v d' entry rd dom rx ry graph z (h z) a₂ t b₂).1⟩)

end IU13B1.BranchLift
