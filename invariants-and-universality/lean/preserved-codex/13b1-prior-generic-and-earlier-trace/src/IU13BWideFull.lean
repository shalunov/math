import IU13BWideSupport

namespace IU13B1.Wide
open IU13B1.Hulls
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
open IU13B1.Sparse IU13B2.Dyadic.Fragment
open IU13B1.Supports IU13B1.Motion IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}
variable {H₀ h₀ l₀ l₁ b₁ U₁ τ₁ K₁ t₁ : (s₀.world g).obj}


def Applies (h l t K f U b τ T' C' E' u' a' t' U' x y : (s₀.world g).obj)
    (yes : Bool) :=
  let M := s₀.world g
  let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
  ∃ A' l', M.Map l' M.omega A' ∧
    (∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Induced M T' C' E' Z →
      Visible ι I Z → t' ∈ Z → Decode.Correct ι I h U' a' x) ∧
    ∀ {Z}, ∀ z : Generic (internalOrder (tail_order (checkInclusion s₀.site (s₀.before g))
      (cut_order s₀.it.orderOn k) v)) Z,
      ∀ W I, Induced M T' C' E' I → Visible (checkInclusion B z) (z.name W) I → t' ∈ I →
      let rd := fun a => z.name (translated B W a)
      (Test M Y₀ l l' Z I ↔ rd u' = z.name t) ∧
      (Test M Y₀ l l' Z I → z.mem (z.name t) (z.name K) ∧ rd a' = z.name b ∧
        rd a' = z.name τ ∧
        ((extension B z).atPair (z.name f) (check B z x) (check B z y) →
          Ask B z yes t K f U b x y ∧ AtFull s₀ g k d₀ i yes t K f U b x y))

theorem applies [Countable V.obj] (sys : System V P L T D φ ψ)
    (r : Runs (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v))
      h₀ l₀ t₁ K₁ f₁ U₁ b₁ τ₁ C' E₀ T₀ r₀ y₀ t₀ U₀ x₀ z₁ yes) :
    Applies s₀ g k d₀ i v h₀ l₀ t₁ K₁ f₁ U₁ b₁ τ₁ T₀ C' E₀ r₀ y₀ t₀ U₀ x₀ z₁ yes := by
  obtain ⟨A',l',m,u,w⟩ := r
  refine ⟨A',l',m,u,?_⟩
  intro Z z W I j vis tm rd
  obtain ⟨e,k'⟩ := w z W I j vis tm
  have y := support s₀ g k d₀ i v (l₀ := l₀) (l₁ := l') (Z₁ := I) sys z
  refine ⟨y.trans e,?_⟩
  intro t
  obtain ⟨a,b,c,j'⟩ := k' (y.mp t)
  refine ⟨a,b,c,?_⟩
  intro m
  exact ⟨(j' m).1,(at_full s₀ g k d₀ i v _ _ _ _ _ _ _ _).mp (j' m).2⟩

end IU13B1.Wide
