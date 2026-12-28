import IU13BPriorPriorName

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

variable {Z' : Set (s₀.world g).obj} (z' : Generic (tripleOrder stock) Z')
variable {V₀ ρ₀ : (s₀.world g).obj}
  (cv : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (lk : Link s₀ g stock V₀ ρ₀)

variable {G₁ : Set V.obj} (h : Generic (internalOrder s₀.it.orderOn) G₁)
  (N : Presentation (tripleOrder stock))
variable {Q₂ R₂ X₃ Y₃ U₃ H₃ : (s₀.world g).obj}
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (s₃ : Cross.Stage (s₀.world g) P₂ L₂ T₂ D₂ Q₂ R₂ (s₀.world g).empty)
    (mt₃ : Mounted s₃ X₃ Y₃ U₃ H₃)
    {G₃ G₄ : Set (s₀.world g).obj}
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃)) (N₃ : Presentation (tripleOrder stock₃))
    (h₃ : Generic (internalOrder s₃.it.orderOn) G₄)

include cv lk in
theorem recombine (w : Pulse s₀ g stock N z' h) :
    Pull (s₀.world g) V₀ ρ₀ Z' =
      projected (checkInclusion s₀.site (s₀.before g)) (segment V G₁ R) := by
  ext x
  constructor
  · intro vx
    obtain ⟨p,⟨ip,_⟩,rfl⟩ := (cv _).mp vx.1
    exact (projected_iff _ _).mpr ⟨(w.2.1 _ ip).mpr ((beat s₀ g stock z' cv lk ip).mp vx),ip⟩
  rintro ⟨p,⟨py,ip⟩,rfl⟩
  exact (beat s₀ g stock z' cv lk ip).mpr ((w.2.1 _ ip).mp py)

theorem carry_names {V' : ZFCModel.{0}} {B' : IU11121.Forcing.Order V'.toSets}
    {F' : Set V'.obj} (e : Inclusion V V') (M : Presentation Ω)
    (y : Generic Ω Z) (M' : Presentation B') (y' : Generic B' F')
    (j : Inclusion (extension M y) (extension M' y'))
    (c : ∀ x, j.j ((checkInclusion M y).j x) = (checkInclusion M' y').j (e.j x))
    {τ' : V'.obj} (v : Visible (checkInclusion M' y') (y'.name τ') (projected e Z)) :
    j.j (filterObj M y) = y'.name τ' ∧
    ∀ u, j.j (y.name u) = y'.name (translated M' τ' (e.j u)) := by
  have d : j.j (filterObj M y) = y'.name τ' := by
    apply (extension M' y').laws.ext
    intro x
    refine (j.members _ _).trans (Iff.trans ?_ (v x).symm)
    constructor
    · rintro ⟨b,m,rfl⟩
      obtain ⟨p,pg,rfl⟩ := (filter_mem M y _).mp m
      exact ⟨_,⟨p,pg,rfl⟩,(c _).symm⟩
    rintro ⟨_,⟨p,pg,rfl⟩,rfl⟩
    exact ⟨_,(filter_mem M y _).mpr ⟨_,pg,rfl⟩,c _⟩
  refine ⟨d,fun u => ?_⟩
  exact (congrArg j.j (interpret_name M y u).symm).trans
    ((interpret_lift j _ _).trans ((congrArg₂ (interpret (extension M' y')) d (c u)).trans
      (name_translated M' y' τ' (e.j u)).symm))

end IU13B1.Prior
