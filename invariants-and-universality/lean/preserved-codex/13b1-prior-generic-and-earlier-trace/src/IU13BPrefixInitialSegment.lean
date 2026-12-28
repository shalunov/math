import IU13BPrefixFirstVote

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
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {X₂ ρ₂ : (s₀.world g).obj} {Z₂ F₂ : Set (s₀.world g).obj}

include k₀ car in
theorem first_order
    (c : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) X₂)
    (lk : Link s₀ g stock X₂ ρ₂)
    (y : Generic (tripleOrder stock) F₂)
    (z : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)
    (rel : Pull (s₀.world g) X₂ ρ₂ F₂ = Motion.View (s₀.world g) X₂ Z₂)
    (m : (s₀.world g).mem p₂ Y₀)
    (h : early (s₀.world g) p₂ ((checkInclusion s₀.site (s₀.before g)).j (V.succ a))) :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    p₂ ∈ Z₂ ↔ ∀ v, M.atPair p₂ (e.j a) v →
      interpret M (filterObj s₀.site (s₀.before g)) v ∈ F₂ := by
  intro M e
  obtain ⟨r₀,⟨rj,pre⟩,rfl⟩ := (car _).mp m
  have pr := ((k₀ _).mp rj).1
  have h₀ := (c _).mpr ⟨r₀,⟨(s₀.right _).mpr ⟨pr,(early_iff e).mp h⟩,pre⟩,rfl⟩
  constructor
  · intro i v m'
    obtain ⟨a',u,o,k,rfl⟩ := Large.Emb.Eval.old_edge e m'
    obtain rfl := e.inj _ _ k
    have w : e.j r₀ ∈ Pull M X₂ ρ₂ F₂ := by rw [rel]; exact ⟨h₀,i⟩
    obtain ⟨_,_,b₁,l⟩ := w
    rw [interpret_name]
    exact y.weaker _ b₁ _ ((lk _ h₀ _ (y.valid _ b₁)).mp l _ o)
  intro w
  have ok : e.j r₀ ∈ Pull M X₂ ρ₂ F₂ := by
    by_cases ht : ∃ u, V.atPair r₀ a u
    · obtain ⟨u,r⟩ := ht
      have b₁ := w _ ((e.graph _ _ _).mpr r)
      rw [interpret_name] at b₁
      refine ⟨h₀,_,b₁,(lk _ h₀ _ (y.valid _ b₁)).mpr ?_⟩
      intro t v
      obtain rfl := ((s₀.it.conditions _).mp pr).1.2.1 _ _ _ r v
      exact IU11121.Forcing.self (y.valid _ b₁)
    obtain ⟨_,m'⟩ := y.nonempty
    exact ⟨h₀,_,m',(lk _ h₀ _ (y.valid _ m')).mpr fun _ b => (ht ⟨_,b⟩).elim⟩
  rw [rel] at ok
  exact ok.2

end IU13B1.Causal
