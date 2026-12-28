import IU13BPriorTicket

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


theorem ticket_iff {E' : ZFCModel.{0}} (e : Inclusion V E')
    {F o k μ X I : E'.obj}
    (ini : Initial E' F k X) (read : I = interpret E' X μ) (seen : Visible e I G) :
    Ticket E' F o k (e.j a) μ (e.j p) ↔
    ∃ t ∈ G, Bank13B2.Prefix V p a t ∧ ∀ u, V.atPair p a u → Causal.Slot E' F o k I (e.j u) := by
  constructor
  · rintro ⟨Y,h,I',z,t,m,pr,u⟩
    obtain rfl := initial_eq ini h
    obtain rfl := read.trans z.symm
    obtain ⟨x,h,rfl⟩ := (seen _).mp m
    obtain ⟨y,l⟩ := prefix_exists V p a
    obtain rfl := e.inj _ _ (eq_pre pr (image_prefix e l))
    exact ⟨_,h,l,fun i v => u _ ((e.graph _ _ _).mpr v)⟩
  rintro ⟨x,h,l,r⟩
  refine ⟨_,ini,_,read,_,(seen _).mpr ⟨_,h,rfl⟩,image_prefix e l,?_⟩
  intro y b
  obtain ⟨i,w,c,e₀,rfl⟩ := Large.Emb.Eval.old_edge e b
  obtain rfl := e.inj _ _ e₀
  exact r _ c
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

include mt in
theorem eligible (hp : V.mem p P) (pr : Bank13B2.Prefix V p a q)
    (m : q ∈ segment V G Q) (at' : V.atPair p a u) :
    Triple stock ((s₀.before g).name u) := by
  obtain ⟨_,_,_,tab,_⟩ := mt.evaluated g stock
  obtain ⟨z,_,kz,rfl,per⟩ := ((s₀.it.conditions _).mp hp).2 _ _ at'
  exact tab.names u ⟨z,(eq_pre pr kz) ▸ m,per⟩

end IU13B1.Prior
