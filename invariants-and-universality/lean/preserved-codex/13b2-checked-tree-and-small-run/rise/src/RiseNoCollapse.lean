import RiseDecide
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

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}


theorem reflect_count (sys : System V P L T D₀ φ₀ ψ₀)
    (j : V.mem J V.omegaTwo ∨ J = V.omegaTwo) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (m : Count (extension M g) ((checkInclusion M g).j X)) : Count V X := by
  let e := checkInclusion M g
  obtain ⟨f,l,z⟩ := m
  obtain ⟨τ,rfl⟩ := as_name g f
  obtain ⟨Y,y⟩ := V.cartesian X V.omega
  obtain ⟨U,t⟩ := Cross.digits M Y τ
  obtain ⟨S,c,d⟩ := decide_index V _ _ X U (graph_order M)
  obtain ⟨A,a,_,s,_,h⟩ := all_readers sys j k M S c g
  apply unique_count (P := M.carrier) (L := M.edges) (U := U) a
  intro x x₀
  have w := (e.mem _ _).mpr x₀
  obtain ⟨i,i₀,ai⟩ := (digit e _).mp (l.2 _ w).1
  have v := (positive_graph M g y t x₀ i₀).mp
    (by rw [ai]; exact (l.2 _ w).2)
  obtain ⟨p,p₀,u⟩ := v
  obtain ⟨q,x',b,b₀,c',r⟩ := ground_index M g d s h i₀ x₀ p₀ u
  have uniq (z') (m' : V.mem z' X) (v' : HasValue V M.carrier M.edges U z' i q) : z' = x := by
    have val := (positive_graph M g y t m' i₀).mpr ⟨_,b,v'⟩
    exact e.inj _ _ (z _ _ ((e.mem _ _).mpr m') w ((map_at l val).trans ai))
  obtain rfl := uniq _ c' r
  exact ⟨_,_,i₀,b₀,r,uniq⟩

theorem ordinal_up {E : ZFCModel.{0}} (e : Inclusion V E) (o : V.Ordinal a) :
    E.Ordinal (e.j a) := by
  have f {x} (m : V.isTrans x) : E.isTrans (e.j x) := by
    intro y y₀ z z₀
    obtain ⟨u,k,rfl⟩ := (e.members _ _).mp y₀
    obtain ⟨v,t,rfl⟩ := (e.members _ _).mp z₀
    exact (e.mem _ _).mpr (m _ k _ t)
  refine ⟨f o.1,?_,?_⟩
  · intro x i
    obtain ⟨_,l,rfl⟩ := (e.members _ _).mp i
    exact f (o.2.1 _ l)
  intro x y i j
  obtain ⟨_,l,rfl⟩ := (e.members _ _).mp i
  obtain ⟨_,m,rfl⟩ := (e.members _ _).mp j
  rw [e.mem,e.mem]
  exact (o.2.2 _ _ l m).imp (congrArg e.j) id

end IU13B2.Dyadic.InternalTree.Rise
