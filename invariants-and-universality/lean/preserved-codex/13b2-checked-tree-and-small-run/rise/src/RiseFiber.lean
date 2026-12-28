import RiseReflect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable (σ₀ : Cross.Stage V P L T D₀ Q R a)
variable (h₀ : Generic (internalOrder σ₀.it.orderOn) G)
variable (W₀ : Stock (σ₀.world h₀)) (t₀ : DyadicTables T D₀ a σ₀.site (σ₀.before h₀) W₀)

def Fiber (V : ZFCModel.{0}) (a R : V.obj) (G : Set V.obj) (p u : V.obj) :=
  V.mem p R ∧ V.atPair p a u ∧ ∃ x ∈ G, Bank13B2.Prefix V p a x

local notation "I" => segment V G Q

include σ₀ in
theorem functional (i : V.mem p R) (j : V.atPair p a u) (k : V.atPair p a v) : u = v :=
  ((σ₀.it.conditions _).mp ((σ₀.right _).mp i).1).1.2.1 _ _ _ j k

include σ₀ in
theorem permit (f : Fiber V a R I p u) : permitted V T a I u := by
  obtain ⟨i,j,x,k,l⟩ := f
  obtain ⟨y,_,e,rfl,z⟩ := ((σ₀.it.conditions _).mp ((σ₀.right _).mp i).1).2 _ _ j
  exact ⟨_,equal_prefix l e ▸ k,z⟩

include σ₀ in
theorem fiber_below (f : Fiber V a R I p u) (j : V.mem q R) (l : V.atPair L q p)
    (m : ∃ x ∈ I, Bank13B2.Prefix V q a x) :
    ∃ v, Fiber V a R I q v ∧ linked V D₀ a I v u := by
  obtain ⟨x,t,e⟩ := m
  obtain ⟨v,r,d⟩ := ((σ₀.it.order _ _ ((σ₀.right _).mp j).1 ((σ₀.right _).mp f.1).1).mp l)
    _ _ f.2.1
  refine ⟨v,⟨j,r,x,t,e⟩,d.imp id ?_⟩
  rintro ⟨y,k,b⟩
  exact ⟨_,equal_prefix e k ▸ t,b⟩

include σ₀ in
theorem ordered_last (f : Fiber V a R I p u) (i : V.mem q R) (m : Bank13B2.Prefix V q a y)
    (w : V.atPair q a v) (x₀ : Bank13B2.Prefix V p a x) (e : V.atPair L y x)
    (c : v = u ∨ V.atPair D₀ y (V.ordered a (V.ordered v u))) :
    V.atPair L q p := by
  obtain ⟨b,h⟩ := (σ₀.right _).mp f.1
  apply append_below σ₀.it σ₀.here b h ((σ₀.right _).mp i).1 x₀ m e
  intro t j
  obtain rfl := functional σ₀ f.1 f.2.1 j
  exact ⟨_,w,c⟩

end IU13B2.Dyadic.InternalTree.Rise
