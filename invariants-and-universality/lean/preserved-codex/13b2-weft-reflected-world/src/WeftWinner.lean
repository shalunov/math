import WeftOffers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll
variable {O : IU11121.Forcing.Order V.toSets} {M : Presentation O}
variable {φ : Formula}

theorem offer_mono (h : offers V φ M.edges x p w) (l : Refines O q p) :
    offers V φ M.edges x q w :=
  (interpret_iff M _ _ l.1).mpr
    (monotone O _ _ ((interpret_iff M _ _ l.2.1).mp h) l)

theorem choose_least (c : CandidateNames V φ M.carrier M.edges x x X)
    (r : V.WellOrder X R) (v : O.valid p) (h : ∃ w, offers V φ M.edges x p w) :
    ∃ q w, Refines O q p ∧ wins V φ X R M.edges x q w := by
  obtain ⟨u,b,k⟩ := c p ((M.valid p).mpr v) h
  obtain ⟨Y,a⟩ := V.cut X (push M.edges (push x (V.env p)))
    (fun s => canOffer V φ (s 1) (s 2) (s 3) (s 0)) (dCanOffer V φ 1 2 3 0)
  change ∀ y, V.mem y Y ↔ V.mem y X ∧ canOffer V φ M.edges x p y at a
  have uy : V.mem u Y := (a _).mpr ⟨b,p,(M.edge _ _).mpr (IU11121.Forcing.self v),k⟩
  obtain ⟨w,i,j⟩ := r.least Y (fun y hy => ((a _).mp hy).1) ⟨u,uy⟩
  obtain ⟨d,q,l,f⟩ := (a w).mp i
  have t := (M.edge _ _).mp l
  refine ⟨q,w,t,d,f,?_⟩
  rintro z m s ⟨t₁,o,g⟩
  exact j z ((a _).mpr ⟨m,t₁,(M.edge _ _).mpr (((M.edge _ _).mp o).trans t),g⟩) s

theorem win_unique (r : V.WellOrder X R) (g : Generic O G)
    (hp : p ∈ G) (hq : q ∈ G) (a : wins V φ X R M.edges x p w)
    (b : wins V φ X R M.edges x q y) : w = y := by
  obtain ⟨u,_,l,k⟩ := g.directed _ hp _ hq
  rcases r.1 _ _ a.1 b.1 with h|h|h
  · exact h
  · exact (b.2.2 w a.1 h ⟨u,(M.edge _ _).mpr k,offer_mono (M := M) a.2.1 l⟩).elim
  · exact (a.2.2 y b.1 h ⟨u,(M.edge _ _).mpr l,offer_mono (M := M) b.2.1 k⟩).elim

end IU13B2.Dyadic.InternalTree.Loom
