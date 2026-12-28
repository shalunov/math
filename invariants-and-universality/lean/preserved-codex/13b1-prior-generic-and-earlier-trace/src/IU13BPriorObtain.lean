import IU13BPriorEquip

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


variable {h : V.obj}
variable (sys : System V P L T D φ ψ)
    (ha : V.mem a V.omegaTwo) (hd : V.mem d V.omegaTwo) (la : V.sub a d)
    (lc : Cut V P a Q) (kc : Cut V P d J)
    (small : Count V S) (ml : Functional V l) (mb : Functional V b)
    (mu : Functional V u) (mh : Functional V h)

include sys ha hd la lc kc small ml mb mu mh in
theorem master_below (z' : Generic (internalOrder (cut_order sys.iter.orderOn lc)) Z)
    (hp : Viable V J a Z p) :
    ∃ A q, Managed V A V.omega S l b u h ∧ Viable V J a Z q ∧ V.atPair L q p ∧
      Reading.Master V J L A q := by
  obtain ⟨p₀,x,xz,pr⟩ := hp
  obtain ⟨φ',d'⟩ := eligibleF 1 2 3 4 5 6 7 8 9 10 0
  obtain ⟨B,t⟩ := V.cut Q (push J (push L (push a (push p (push V.omega
    (push S (push l (push b (push u (V.env h)))))))))) _ ⟨φ',d' V⟩
  change ∀ r, V.mem r B ↔ V.mem r Q ∧ Eligible V J L a p V.omega S l b u h r at t
  obtain ⟨r,k,n|n⟩ := z'.ground B
  · obtain ⟨_,A,q,e,m,rq,qp⟩ := (t _).mp n
    exact ⟨A,q,e,⟨m.1,_,k,rq⟩,qp,m⟩
  obtain ⟨y,zy,yr,yx⟩ := z'.directed _ k _ xz
  obtain ⟨c,cq,cy,e⟩ := equip sys ha hd la lc kc small ml mb mu mh p₀ pr (z'.valid _ zy) yx.2.2
  exact (n c ⟨cq,z'.valid _ k,(cut_order sys.iter.orderOn lc).transitive _ _ _ cq
    (z'.valid _ zy) (z'.valid _ k) cy yr.2.2⟩ ((t _).mpr ⟨cq,e⟩)).elim

end IU13B1.Prior
