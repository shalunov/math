import IU13BPriorPulse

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

include z' cv lk in
theorem beat (m : V.mem p R) :
    let e := checkInclusion s₀.site (s₀.before g)
    e.j p ∈ Pull (s₀.world g) V₀ ρ₀ Z' ↔
      ∃ q ∈ segment V G Q, Bank13B2.Prefix V p a q ∧
        ∀ u, V.atPair p a u → (s₀.before g).name u ∈ Z' := by
  intro e
  constructor
  · rintro ⟨i,c,h,t⟩
    obtain ⟨p',⟨_,q,b,r⟩,j⟩ := (cv _).mp i
    obtain rfl := e.inj _ _ j
    exact ⟨q,b,r,fun u k => z'.weaker _ h _ (((lk _ i _ (z'.valid _ h)).mp t) _ k)⟩
  rintro ⟨q,b,r,f'⟩
  have i := (cv _).mpr ⟨_,⟨m,q,b,r⟩,rfl⟩
  by_cases slot : ∃ u, V.atPair p a u
  · obtain ⟨u,h⟩ := slot
    have uh := f' _ h
    refine ⟨i,_,uh,(lk _ i _ (z'.valid _ uh)).mpr ?_⟩
    intro v l
    obtain rfl := ((s₀.it.conditions _).mp ((s₀.right _).mp m).1).1.2.1 _ _ _ h l
    exact IU11121.Forcing.self (z'.valid _ uh)
  obtain ⟨c,h⟩ := z'.nonempty
  exact ⟨i,_,h,(lk _ i _ (z'.valid _ h)).mpr fun _ k => (slot ⟨_,k⟩).elim⟩

theorem push_visible {K' N' : ZFCModel.{0}} (e : Inclusion V K') (j : Inclusion K' N')
    (k : Inclusion V N') (eq : ∀ x, j.j (e.j x) = k.j x)
    {F' : K'.obj} (v : Visible e F' G) :
    Visible k (j.j F') G := by
  intro x
  rw [j.members]
  constructor
  · rintro ⟨b,m,rfl⟩
    obtain ⟨q,t,rfl⟩ := (v _).mp m
    exact ⟨_,t,(eq _).symm⟩
  rintro ⟨p,t,rfl⟩
  exact ⟨_,(v _).mpr ⟨_,t,rfl⟩,eq _⟩

end IU13B1.Prior
