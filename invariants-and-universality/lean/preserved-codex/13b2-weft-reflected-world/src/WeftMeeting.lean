import WeftWinner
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

theorem winning_seen (c : CandidateNames V φ M.carrier M.edges x x X)
    (r : V.WellOrder X R) (g : Generic O G) (hp : p ∈ G)
    (h : offers V φ M.edges x p w) : ∃ q ∈ G, ∃ a, wins V φ X R M.edges x q a := by
  obtain ⟨Y,b⟩ := V.cut M.carrier (push X (push R (push M.edges (V.env x))))
    (fun s => ∃ a, wins V φ (s 1) (s 2) (s 3) (s 4) (s 0) a)
    (by apply D.some; exact dWins V φ 2 3 4 5 1 0)
  change ∀ q, V.mem q Y ↔ V.mem q M.carrier ∧ ∃ a, wins V φ X R M.edges x q a at b
  obtain ⟨q,k,j|j⟩ := g.ground Y
  · exact ⟨q,k,((b q).mp j).2⟩
  obtain ⟨z,_,u,t⟩ := g.directed _ hp _ k
  obtain ⟨m,y,l,a⟩ := choose_least c r u.1 ⟨_,offer_mono (M := M) h u⟩
  exact (j m (l.trans t) ((b m).mpr ⟨(M.valid m).mpr l.1,y,a⟩)).elim

def weighted (V : ZFCModel.{0}) (φ : Formula) (X R L x b p : V.obj) :=
  ∃ w t, wins V φ X R L x p w ∧ V.atPair w b t ∧ V.atPair L p t

theorem dWeighted (V : ZFCModel.{0}) (φ : Formula) (X R L x b p : Nat) :
    V.D (fun s => weighted V φ (s X) (s R) (s L) (s x) (s b) (s p)) := by
  unfold weighted
  apply D.some
  apply D.some
  exact (dWins V φ (X+2) (R+2) (L+2) (x+2) (p+2) 1).both
    ((D.atPair V 1 (b+2) 0).both (D.atPair V (L+2) (p+2) 0))

theorem weighted_name (M : Presentation O) (φ : Formula) (X R x : V.obj) :
    ∃ N, (∀ b p, V.atPair N b p ↔ weighted V φ X R M.edges x b p) ∧
      (∀ i, V.mem i N → ∃ b p, i = V.ordered b p) := by
  let Y := V.sUnion (V.sUnion (V.sUnion X))
  obtain ⟨N,k⟩ := V.relate Y M.carrier (push X (push R (push M.edges (V.env x))))
    (fun s => weighted V φ (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (dWeighted V φ 5 6 7 8 0 1)
  change V.Rel Y M.carrier N (weighted V φ X R M.edges x) at k
  refine ⟨N,?_,?_⟩
  · intro b p
    constructor
    · intro d
      obtain ⟨_,_,a,u,l⟩ := k.1 _ d
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
      exact (k.2 _ _ a u).mp d
    intro e
    obtain ⟨w,t,a,u,l⟩ := e
    have h : V.atPair (V.sUnion X) b t := (V.laws.union_spec _ _).mpr ⟨_,a.1,u⟩
    exact (k.2 _ _ (Cross.child_mem h) ((M.valid _).mpr ((M.edge _ _).mp l).1)).mpr ⟨w,t,a,u,l⟩
  intro i t
  obtain ⟨_,_,_,_,p⟩ := k.1 _ t
  exact ⟨_,_,p⟩

end IU13B2.Dyadic.InternalTree.Loom
