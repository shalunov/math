import TreeMixedValue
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

def CutOut (M : ZFCModel.{0}) (D : M.obj → M.obj → M.obj → M.obj → Prop) (x o z : M.obj) :=
  ∃ c, (∀ y, M.mem y c ↔ M.sub y o) ∧ ∀ t, M.mem t x ↔ D o c z t

def Describes (D : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → M.obj → Prop)
    (φ : Formula) :=
  ∀ M s, φ.holds M.mem s ↔ CutOut M (D M) (s 0) (s 1) (s 2)

theorem codes (D : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → M.obj → Prop)
    (r : ∀ i j k l, Uniform (fun M s => D M (s i) (s j) (s k) (s l))) :
    ∃ φ, Describes D φ := by
  change Uniform (fun M s => CutOut M (D M) (s 0) (s 1) (s 2))
  unfold CutOut
  repeat first | apply r | apply memF | apply subF | apply cond | apply con | apply allF | apply exF

theorem cutoff {D : V.obj → V.obj → V.obj → V.obj → Prop} :
    CutOut V D x V.omega V.empty ↔ ∀ t, V.mem t x ↔ D V.omega (C V) V.empty t := by
  constructor
  · rintro ⟨c,e,r⟩
    obtain rfl := V.laws.ext c (C V) fun z => (e z).trans (V.laws.power_spec _ _).symm
    exact r
  exact fun p => ⟨_,V.laws.power_spec _,p⟩

def Clean (W : Stock V) (T : Presentation (tripleOrder W)) :=
  ∀ z, V.mem z T.edges → ∃ x y, z = V.ordered x y

theorem clean_exists (W : Stock V) : ∃ B, Clean W B := by
  obtain ⟨B⟩ := triple_presentation W
  obtain ⟨N,n⟩ := V.relate B.carrier B.carrier (V.env B.edges)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  have eq (x y) : V.atPair N x y ↔ Refines (tripleOrder W) x y := by
    constructor
    · intro a
      obtain ⟨_,_,i,j,l⟩ := n.1 _ a
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
      exact (B.edge _ _).mp ((n.2 _ _ i j).mp a)
    intro a
    exact (n.2 _ _ ((B.valid _).mpr a.1) ((B.valid _).mpr a.2.1)).mpr ((B.edge _ _).mpr a)
  refine ⟨⟨B.carrier,N,B.valid,eq⟩,?_⟩
  intro z r
  obtain ⟨_,_,_,_,e⟩ := n.1 _ r
  exact ⟨_,_,e⟩

theorem graph_clean (W : Stock V) (B : Presentation (tripleOrder W)) (m : Clean W B)
    (t : V.obj) : V.mem t B.edges ↔ Graph V V.omega (C V) V.empty t := by
  constructor
  · intro e
    obtain ⟨_,_,rfl⟩ := m _ e
    exact (graph_pair W).mpr ((B.edge _ _).mp e)
  rintro ⟨x,y,rfl,g⟩
  exact (B.edge _ _).mpr ((graph_pair W).mp ⟨_,_,rfl,g⟩)
end SyntaxAll

end IU13B2.Dyadic.InternalTree
