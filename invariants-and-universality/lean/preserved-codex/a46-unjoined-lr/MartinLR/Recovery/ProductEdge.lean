import MartinLR.Recovery.FreshBit
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
def lhs (n w : N M) := Cyl (evenPart (sample w)) n
def rhs (n w : N M) := Cyl (oddPart (sample w)) n

def ProdEdge (r s : Real M) (n w v : N M) :=
  Level (ev (ev n)) v ∧ PairEdge r s n (lhs (ev n) w) (lhs (ev n) v) ∧
    rhs (ev n) w = rhs (ev n) v

theorem lhsD {I : Γ → N M} (n : N M) (v : Num A I) :
    Num A (fun z => lhs n (I z)) := cylD (evenD (sampleD v)) (Num.const _)

theorem rhsD {I : Γ → N M} (n : N M) (v : Num A I) :
    Num A (fun z => rhs n (I z)) := cylD (oddD (sampleD v)) (Num.const _)

theorem prod_edgeD (r s : Real M) (n : N M) : SeqDef M (ProdEdge r s n) :=
  fun t w => (IU821FO.levelD (Num.const _) w).and
    ((pair_edgeD r s n (lhsD _ t) (lhsD _ w)).and ((rhsD _ t).eq (rhsD _ w)))

theorem same_code (e : Cyl x n = Cyl y n) : Agree x y n :=
  agreeCyl (by rw [e];exact own _ _)

theorem prod_bound (h : Separated i r s ∨ Separated i s r) (l : i ≤ n) (w : N M) :
    count (ProdEdge r s n w) ≤ cap i := by
  have a := finite_level (SeqDef.row (prod_edgeD r s n) w) (n:=ev (ev n)) (fun _ v => v.1)
  have b := finite_level (SeqDef.row (pair_edgeD r s n) (lhs (ev n) w))
    (n:=ev n) (fun _ v => v.1)
  apply ll _ (multiplicity h l (front n (lhs (ev n) w)) (hidden n (lhs (ev n) w)))
  have d : Inside (lhs (ev n)) := graph_exists (lhsD _ (Num.norm (V.root M)))
  apply a.le b d (fun _ v => v.2.1)
  intro u z x y e
  apply canonical_agree x.1 y.1
  have g := inter_agree (same_code e) (same_code (x.2.2.symm.trans y.2.2))
  simpa only [join_parts] using g

theorem lhs_cyl (x y : Real M) (n : N M) : lhs n (Cyl (join x y) (ev n)) = Cyl x n := by
  have h := (split_agree (agreeCyl (sample_mem (Cyl (join x y) (ev n))))).1
  rw [even_join] at h
  exact (cyl_eq h).symm

theorem rhs_cyl (x y : Real M) (n : N M) : rhs n (Cyl (join x y) (ev n)) = Cyl y n := by
  have h := (split_agree (agreeCyl (sample_mem (Cyl (join x y) (ev n))))).2
  rw [odd_join] at h
  exact (cyl_eq h).symm

theorem edge_of_triple (n : N M) (t : Real M) (u : Move (evenPart c) (oddPart c) x r)
    (v : Move (evenPart c) (oddPart c) y s) :
    ProdEdge r s n (Cyl (join (join x y) t) (ev (ev n))) (Cyl (join c t) (ev (ev n))) := by
  rw [ProdEdge,lhs_cyl,lhs_cyl,rhs_cyl,rhs_cyl]
  exact ⟨⟨_,rfl⟩,edge_of_pair n u v,rfl⟩
end Triangle
end MartinLR.Recovery
