import IU13BPriorBounded

namespace IU13B1.Prior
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
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


theorem one_sided (sub : G ⊆ Z) (r : Scan V π v (Stream V b G) i) :
    Scan V π v (Stream V b Z) i := by
  obtain ⟨n,⟨l,t⟩,u⟩ := r
  exact ⟨n,⟨l,sub t⟩,u⟩

theorem early_from_scan (N : Presentation Ω') (z : Generic Ω Z) (g : Generic Ω' G)
    (cut : G = segment V Z X)
    (mf : V.Map b V.omega A) (real₀ : real (extension M z) (z.name τ))
    (read : ∀ i, V.mem i V.omega → (z.mem (check M z i) (z.name τ) ↔
      Scan V π v (Stream V b Z) i))
    (hit : ∀ i, V.mem i V.omega → Scan V π v (Stream V b Z) i →
      Scan V π v (Stream V b G) i) :
    EarlyCode M z τ X := by
  let e := checkInclusion M z
  let l := checkInclusion N g
  obtain ⟨F,r,_⟩ := segment_object M z X
  refine ⟨_,r,?_⟩
  rw [←cut] at r
  obtain ⟨j,t,c,_⟩ := embed_extension N g r
  obtain ⟨σ,w⟩ := Supports.smaller N mf π v
  refine ⟨σ,(t _).symm.trans ?_⟩
  have left := (extension M z).laws.power_spec _ _ |>.mp (real_image j (w g).1)
  have right := ((extension M z).laws.power_spec _ _).mp real₀
  apply (extension M z).laws.ext
  intro y
  by_cases m : (extension M z).mem y (extension M z).omega
  · obtain ⟨i,mi,rfl⟩ := (SyntaxTree.digits e y).mp m
    have eq : j.j (l.j i) = e.j i := c i
    have toZ : G ⊆ Z := fun x h => (show x ∈ segment V Z X from cut ▸ h).1
    refine (iff_of_eq (congrArg (fun x => (extension M z).mem x (j.j (g.name σ))) eq.symm)).trans
      ((j.mem _ _).trans (((w g).2 i mi).trans (Iff.trans ?_ (read i mi).symm)))
    exact ⟨one_sided toZ,hit i mi⟩
  exact iff_of_false (fun h => m (left _ h)) (fun h => m (right _ h))

end IU13B1.Prior
