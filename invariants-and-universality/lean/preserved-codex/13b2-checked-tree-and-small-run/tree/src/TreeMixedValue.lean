import TreeMix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

variable {O : IU11121.Forcing.Order V.toSets} (B : Presentation O)
variable {G : Set V.obj} (h : Generic O G) {o : V.obj}

theorem value {φ : Formula} (n : Mixed V φ B.carrier B.edges o z N)
    (a : (extension B h).obj)
    (spec : ∀ y, φ.holds h.mem (h.name ∘ Arg V y o z) ↔ h.name y = a) :
    h.name N = a := by
  obtain ⟨X,d,t,_⟩ := n
  have k (y) : h.name y = a ↔ ∃ p ∈ G, Interpret V B.edges (Arg V y o z) φ p :=
    (spec y).symm.trans (satisfaction B h _ _)
  obtain ⟨y,eq⟩ := as_name h a
  obtain ⟨p,b,l⟩ := (k _).mp eq
  obtain ⟨w,j,u⟩ := d _ ((B.valid _).mpr (h.valid p b)) ⟨y,l⟩
  have c := (k w).mpr ⟨_,b,u⟩
  apply (extension B h).laws.ext
  intro i
  change h.mem i (h.name N) ↔ h.mem i a
  constructor
  · intro e
    obtain ⟨r,q,m,x,rfl⟩ := (h.members _ _).mp e
    obtain ⟨w',v,_,o,y,j⟩ := (t _ _).mp x
    rw [← (k w').mpr ⟨_,m,j⟩]
    exact (h.members _ _).mpr ⟨_,_,h.weaker _ m _ ((B.edge _ _).mp y),o,rfl⟩
  intro e
  rw [← c] at e
  obtain ⟨r,q,m,x,rfl⟩ := (h.members _ _).mp e
  obtain ⟨v,z,a₀,b₀⟩ := h.directed _ b _ m
  have s := monotone O _ _ ((interpret_iff B _ _ a₀.2.1).mp u) a₀
  exact (h.members _ _).mpr ⟨_,_,z,(t _ _).mpr
    ⟨w,q,j,x,(B.edge _ _).mpr b₀,(interpret_iff B _ _ a₀.1).mpr s⟩,rfl⟩

theorem nat_name (m : Checked V B.carrier V.omega o) :
    h.name o = (extension B h).omega := (check_eq B h m).symm

theorem zero_name (m : Checked V B.carrier V.empty z) :
    h.name z = (extension B h).empty :=
  (check_eq B h m).symm.trans (StemCode.lift_empty (Cross.checkInclusion B h))
end SyntaxAll

end IU13B2.Dyadic.InternalTree
