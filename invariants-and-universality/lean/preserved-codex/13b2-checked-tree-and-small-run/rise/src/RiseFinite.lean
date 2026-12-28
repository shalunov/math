import RiseInduct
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


open Reading Cross

theorem missed (M : Presentation O) (l : O.valid q)
    (h : ¬Reading.Master V M.carrier M.edges A q) :
    ∃ p D, Refines O p q ∧ V.mem D A ∧ DenseOn V M.carrier M.edges D ∧
      (∀ z, V.mem z A → V.mem z D → ¬Bank13B2.common V M.carrier M.edges p z) ∧
      ∀ {G : Set V.obj}, Generic O G → p ∈ G → q ∈ G ∧ ¬Hits V M.carrier M.edges A G := by
  unfold Reading.Master at h
  have b := not_and.mp h ((M.valid _).mpr l)
  push Not at b
  obtain ⟨D,i,d,p,_,k,b⟩ := b
  have e := (M.edge _ _).mp k
  refine ⟨p,D,e,i,d,b,?_⟩
  intro G g t
  refine ⟨g.weaker _ t _ e,?_⟩
  intro m
  obtain ⟨z,w,a,y⟩ := m D i d
  obtain ⟨r,_,u,v⟩ := g.directed _ t _ w
  exact b z a y ⟨_,(M.valid _).mpr u.1,(M.edge _ _).mpr u,(M.edge _ _).mpr v⟩

theorem finite_reader (sys : Construction.System V P L T D₀ φ₀ ψ₀)
    (na : V.mem n V.omega) (c : Cut V P n Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (τ : V.obj) (l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f V.omega b π τ d r v X Y Z l ∧ (∀ x ∈ params, V.mem x A) ∧
      (∀ i, V.mem i V.omega → Works V P L A i) ∧
      ∀ p, V.mem p Q → V.mem p A →
        ∃ q, V.atPair L q p ∧ Reading.Master V M.carrier M.edges A q ∧
          ∀ {G : Set V.obj} (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G),
            q ∈ G → Hits V M.carrier M.edges A G ∧ Pass V π d r X Y (Stream V b G) ∧
            ∀ i, V.mem i V.omega →
              ((extension M g).mem (IU11121.Extension.check M g i) (g.name τ) ↔
                Scan V π v (Stream V b G) i) := by
  obtain ⟨k,χ,H,A,U,f,b,π,d,r,v,X,Y,Z,h,w,j,y⟩ :=
    prepared sys M V.omega τ (sub_bound (refl _)) l params
  have all := finite_works sys.iter w.closed j w.collapse.hull.digits
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,y,all,?_⟩
  intro p i m
  obtain ⟨q,t,s⟩ := all n na Q c p i m
  have u := (master_graph (cut_order sys.iter.orderOn c) M).mpr s
  exact ⟨q,t,u,fun g k₀ => ⟨master_hits M u g k₀,w.master_test u g k₀⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
