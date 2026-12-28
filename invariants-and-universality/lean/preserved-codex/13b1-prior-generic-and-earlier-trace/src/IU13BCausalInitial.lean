import IU13BCausalPrevious

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}

variable (N : Presentation Ω) (g : Generic Ω G)

theorem initial_cut (m : ∀ p ∈ G, V.mem p P) (c : Cut V P k Q)
    {X : (extension N g).obj}
    (h : ∀ z, (extension N g).mem z X ↔ (extension N g).mem z (filterObj N g) ∧
      (extension N g).mem z ((checkInclusion N g).j Q)) :
    Initial (extension N g) (filterObj N g) ((checkInclusion N g).j k) X := by
  let e := checkInclusion N g
  intro z
  refine (h _).trans (and_congr_right fun l => ?_)
  obtain ⟨p,u,rfl⟩ := (filter_mem N g z).mp l
  exact (e.mem _ _).trans (((c _).trans (and_iff_right (m _ u))).trans (early_iff e).symm)

theorem read_active (m : ∀ p ∈ G, V.mem p P) (c : Cut V P (V.succ k) R)
    {X H v : (extension N g).obj}
    (h : Initial (extension N g) (filterObj N g) ((checkInclusion N g).j k) X) :
    let E := extension N g
    let e := checkInclusion N g
    Slot E (filterObj N g) E.omega (e.j k) H v ↔
      ∃ p ∈ segment V G R, ∃ u, V.atPair p k u ∧ StepBelow E E.omega (C E)
        (interpret E X (e.j u)) (interpret E H v) := by
  intro E e
  refine (slot_value h).trans ?_
  constructor
  · rintro ⟨r,u,y,z,q,l⟩
    obtain ⟨p,t,rfl⟩ := (filter_mem N g r).mp y
    obtain ⟨i,w,b,i₀,rfl⟩ := Large.Emb.Eval.old_edge e z
    obtain rfl := e.inj _ _ i₀
    have pr : early E (e.j p) (E.succ (e.j i)) := q
    rw [←e.succ] at pr
    exact ⟨_,⟨t,(c _).mpr ⟨m _ t,(early_iff e).mp pr⟩⟩,_,b,l⟩
  rintro ⟨p,y,u,z,b⟩
  refine ⟨_,_,(filter_mem N g _).mpr ⟨_,y.1,rfl⟩,(e.graph _ _ _).mpr z,?_,b⟩
  have h₀ := (early_iff e).mpr ((c _).mp y.2).2
  rwa [e.succ] at h₀

end IU13B1.Causal
