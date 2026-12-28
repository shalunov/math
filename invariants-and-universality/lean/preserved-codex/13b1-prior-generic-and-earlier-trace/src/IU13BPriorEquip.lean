import IU13BPriorFavorite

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


def Functional (V : ZFCModel.{0}) (f : V.obj) := ∃ X Y, V.Map f X Y

variable {h : V.obj}
variable (sys : System V P L T D φ ψ)
    (ha : V.mem a V.omegaTwo) (hd : V.mem d V.omegaTwo) (la : V.sub a d)
    (lc : Cut V P a Q) (kc : Cut V P d J)
    (small : Count V S) (ml : Functional V l) (mb : Functional V b)
    (mu : Functional V u) (mh : Functional V h)

include sys ha hd la lc kc small ml mb mu mh in
theorem equip (hp : V.mem p J) (pr : Bank13B2.Prefix V p a x)
    (kq : V.mem y Q) (yx : V.atPair L y x) :
    ∃ r, V.mem r Q ∧ V.atPair L r y ∧ Eligible V J L a p V.omega S l b u h r := by
  let N := Cross.graph sys.iter.orderOn
  obtain ⟨_,_,_,A,_,_,_,_,_,_,_,_,_,_,high,setup,rdy,inc⟩ :=
    Rise.prepare_full sys N S p small [Causal.missed] [a,d,y,l,b,u,h]
  have va := inc a (by simp)
  obtain ⟨r,ry,m⟩ := Rise.every_cut sys rdy ha va _ lc _ kq (inc y (by simp))
  obtain ⟨q,w,rq,qp⟩ := run_from sys rdy ha va hd (inc d (by simp)) la lc kc m
    setup.name hp pr ((cut_order sys.iter.orderOn lc).transitive _ _ _ m.1 kq
      ((lc _).mpr ⟨(sys.iter.projections.restrict _ ha _ _ ((kc _).mp hp).1 pr).1,
        prefix_early pr⟩) ry yx)
  have c := setup.collapse
  obtain ⟨_,_,e₁⟩ := ml
  obtain ⟨_,_,e₂⟩ := mb
  obtain ⟨_,_,e₃⟩ := mu
  obtain ⟨_,_,e₄⟩ := mh
  refine ⟨r,m.1,ry,A,q,⟨c.hull.count,setup.coords,c.hull.pairs,?_,?_,?_,?_⟩,w,rq,qp⟩
  · exact closed_under c high.transitive e₁ (inc l (by simp))
  · exact closed_under c high.transitive e₂ (inc b (by simp))
  · exact closed_under c high.transitive e₃ (inc u (by simp))
  exact closed_under c high.transitive e₄ (inc h (by simp))

end IU13B1.Prior
