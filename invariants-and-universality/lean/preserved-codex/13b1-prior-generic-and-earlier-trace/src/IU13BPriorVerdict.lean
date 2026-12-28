import IU13BPriorAcross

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

include sys ai dd in
theorem verdict [Countable V.obj] :
    let e := checkInclusion s₀.site (s₀.before g)
    let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)
    Verdict B z₂ (e.j a) := by
  intro e B
  obtain ⟨G',gen,seg,pr,ι,u₀,b₀,f'⟩ := exchange s₀ g k₀ dd ai car z₂
  let N := Cross.graph (cut_order s₀.it.orderOn k₀)
  let h := segment_generic s₀.it dd k₀ gen
  intro p m
  obtain ⟨r,⟨hr,q,j,k⟩,rfl⟩ := (car _).mp ((B.valid _).mp m)
  rw [seg] at j
  obtain ⟨yes,no⟩ := votes sys gen k₀ dd s₀.here hr k j.1
  constructor
  · intro pg i t y
    rw [pr] at pg
    have rg := (projected_iff e _).mp pg
    obtain ⟨x,v,l,rfl,rfl⟩ := Large.Emb.Eval.old_edge e y
    exact across N h e B z₂ ι u₀ b₀ f' (yes rg.1 _ _ l)
  intro ng
  have n : r ∉ G' := by
    intro rg
    apply ng
    rw [pr]
    exact (projected_iff e _).mpr ⟨rg,hr⟩
  obtain ⟨i,v,l,na,f⟩ := no n
  exact ⟨_,_,(e.graph _ _ _).mpr l,fun r => na ((e.mem _ _).mp r),
    across N h e B z₂ ι u₀ b₀ f' f⟩

end IU13B1.Prior
