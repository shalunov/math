import RiseGround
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
variable {φ₀ : Formula}

theorem offer_change (M B : Presentation O) (i : O.valid p) :
    Offer V φ₀ M.edges a R D₀ r w p x ↔ Offer V φ₀ B.edges a R D₀ r w p x := by
  unfold Offer
  simp only [M.edge,B.edge,interpret_iff M _ _ i,interpret_iff B _ _ i]

theorem agency_change (M B : Presentation O) (u : Agency V φ₀ M.carrier M.edges a R A) :
    Agency V φ₀ B.carrier B.edges a R A := by
  intro D r w d i j
  obtain ⟨⟨X,b,m⟩,f⟩ := u _ _ _ d i j
  refine ⟨⟨X,b,?_⟩,?_⟩
  · intro p
    rw [m,M.valid,B.valid]
    apply and_congr_right
    intro h
    refine or_congr (exists_congr fun _ => offer_change M B h) ?_
    refine forall_congr' fun t => ?_
    rw [M.edge,B.edge]
    exact imp_congr_right fun l => not_congr (exists_congr fun _ => offer_change M B l.1)
  rintro p k ⟨x,l⟩
  have h : O.valid p := by
    obtain ⟨_,_,_,_,_,j,_⟩ := l
    exact ((B.edge _ _).mp j).1
  obtain ⟨y,n,o⟩ := f _ k ⟨_,(offer_change M B h).mpr l⟩
  exact ⟨_,n,(offer_change M B h).mp o⟩

theorem master_graph (o : OrderOn V P L) (M : Presentation (internalOrder o)) :
    Reading.Master V M.carrier M.edges A p ↔ Reading.Master V P L A p := by
  have b : M.carrier = P := V.laws.ext _ _ fun _ => M.valid _
  have d (X) : DenseOn V M.carrier M.edges X ↔ DenseOn V P L X := by
    rw [b]
    apply and_congr_right
    intro sub
    exact forall_congr' fun _ => forall_congr' fun hp => exists_congr fun _ =>
      and_congr_right fun m => (M.edge _ _).trans ⟨fun r => r.2.2,fun e => ⟨sub _ m,hp,e⟩⟩
  constructor
  · rintro ⟨k,h⟩
    have hp := (M.valid _).mp k
    refine ⟨hp,?_⟩
    intro X i j y m l
    obtain ⟨z,u,s,t,w,e,f⟩ := h X i ((d X).mpr j) y ((M.valid _).mpr m) ((M.edge _ _).mpr ⟨m,hp,l⟩)
    exact ⟨_,u,s,_,(M.valid _).mp w,((M.edge _ _).mp e).2.2,((M.edge _ _).mp f).2.2⟩
  rintro ⟨k,h⟩
  refine ⟨(M.valid _).mpr k,?_⟩
  intro X i j y m l
  obtain ⟨z,u,s,t,w,e,f⟩ := h X i ((d X).mp j) y ((M.valid _).mp m) ((M.edge _ _).mp l).2.2
  exact ⟨_,u,s,_,(M.valid _).mpr w,(M.edge _ _).mpr ⟨w,(M.valid _).mp m,e⟩,
    (M.edge _ _).mpr ⟨w,((d X).mp j).1 _ s,f⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
