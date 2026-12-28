import IU13BPriorApplied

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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable {N₀ N₁ : ZFCModel.{0}} {e : Inclusion V N₀} {I₀ : N₀.obj} 

def compose (e : Inclusion V N₀) (j : Inclusion N₀ N₁) : Inclusion V N₁ where
  j x := j.j (e.j x)
  inj x y a := e.inj _ _ (j.inj _ _ a)
  members a y := by
    rw [j.members]
    constructor
    · rintro ⟨t,k,rfl⟩
      obtain ⟨l,u,rfl⟩ := (e.members _ _).mp k
      exact ⟨_,u,rfl⟩
    rintro ⟨u,b,rfl⟩
    exact ⟨_,(e.mem _ _).mpr b,rfl⟩

theorem corridor [Countable N₀.obj] (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (h : Generic (internalOrder (cut_order o c)) Z)
    (vis : Visible e I₀ Z) (ok : Viable V P a Z p) :
    ∃ (N₁ : ZFCModel.{0}) (j : Inclusion N₀ N₁) (G : Set V.obj) (I₁ : N₁.obj),
      Countable N₁.obj ∧ Generic (internalOrder o) G ∧ p ∈ G ∧
      Z = segment V G Q ∧ Visible (compose e j) I₁ G := by
  obtain ⟨B,b⟩ := Tail.quotient_set e P Q a vis (fun _ y => h.valid _ y)
  let ord := tail_order e o b
  let A := Cross.graph ord
  obtain ⟨F,z,v⟩ := generate (internalOrder ord) ((b _).mpr ⟨p,ok,rfl⟩)
  obtain ⟨G,g,eq,rfl⟩ := Tail.reverse o pr i c h e b z
  let j := checkInclusion A z
  refine ⟨extension A z,j,G,filterObj A z,extension_countable A z,g,(projected_iff e p).mp v,eq,?_⟩
  intro x
  refine (filter_mem A z x).trans ?_
  constructor
  · rintro ⟨y,⟨q,m,rfl⟩,rfl⟩
    exact ⟨_,m,rfl⟩
  rintro ⟨q,m,rfl⟩
  exact ⟨_,⟨_,m,rfl⟩,rfl⟩

end IU13B1.Prior
