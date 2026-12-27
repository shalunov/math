import IU13BTOffer

/-! Choose one letter at each level by the ground sequence fragment.
The relation has no dependence on the preceding letter. Both its lift
to dependent choice and the deletion of the initial letter are internal. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def liftRel : Formula :=
  (fun (N X R z : Tm) => Eb N fun i => Eb X fun p => Eb X fun q =>
    both (equal z (op i (op p q))) (member (op i q) R))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

def tailRel : Formula :=
  (fun (N X S W z : Tm) => Eb N fun i => Eb X fun p => Eb N fun j =>
    both (equal z (op i p)) (both (member (op i j) S) (member (op j p) W)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5

theorem liftRel_ok : liftRel.Scoped 4 := by decide
theorem tailRel_ok : tailRel.Scoped 5 := by decide
end Expr

variable {g : Ground} {X R : Z}

theorem tail_mem (sep : Separates g.M) (rep : Replaces g.M)
    (mx : X ∈ g.M) {u : ℕ → Z} (mu : seqCode u ∈ g.M) (hx : ∀ i, u i ∈ X) :
    seqCode (fun i => u (i+1)) ∈ g.M := by
  have n := g.U.omega_mem
  have ms := machine_mem g sep rep Primrec.succ
  have cv : Params g.M [seqCode u,machine Nat.succ,X,omegaSet] :=
    cons (cons (cons (cons (by simp [Params]) n) mx) ms) mu
  have box := (g.B.checkFragment g.P).prod n mx
  have q : DecisionFormula.Separate g.M (prod omegaSet X)
      (fun z => ∃ i ∈ omegaSet, ∃ p ∈ X, ∃ j ∈ omegaSet,
        z = pair i p ∧ pair i j ∈ machine Nat.succ ∧ pair j p ∈ seqCode u) :=
    cut g.P g.B sep _ cv _ Expr.tailRel_ok box
  obtain ⟨D,md,r⟩ := q
  suffices seqCode (fun i => u (i+1)) = D by rwa [this]
  apply ZFSet.ext
  intro z
  constructor
  · intro t
    obtain ⟨i,rfl⟩ := mem_range.mp t
    have h := pair_mem_prod.mpr ⟨mem_omegaSet i,hx (i+1)⟩
    exact (r _ (g.P.down box h)).mpr ⟨h,_,mem_omegaSet i,_,hx _,_,mem_omegaSet (i+1),
      rfl,(machine_iff _ _ _).mpr rfl,(seqCode_iff _ _ _).mpr rfl⟩
  · intro h
    obtain ⟨i,hi,p,_,j,hj,rfl,u',t⟩ := ((r _ (g.P.down md h)).mp h).2
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨j,rfl⟩ := mem_range.mp hj
    obtain rfl := (machine_iff _ _ _).mp u'
    exact (seqCode_iff _ _ _).mpr ((seqCode_iff _ _ _).mp t)

theorem select_mem (sep : Separates g.M) (rep : Replaces g.M)
    (mx : X ∈ g.M) (mr : R ∈ g.M) (l : ∀ i, ∃ z ∈ X, pair (digit i) z ∈ R) :
    ∃ w : ℕ → Z, seqCode w ∈ g.M ∧ ∀ i, pair (digit i) (w i) ∈ R := by
  have b := g.B.checkFragment g.P
  have n := g.U.omega_mem
  have cv : Params g.M [R,X,omegaSet] := cons (cons (cons (by simp [Params]) n) mx) mr
  have box := b.prod n (b.prod mx mx)
  have q : DecisionFormula.Separate g.M (prod omegaSet (prod X X))
      (fun z => ∃ i ∈ omegaSet, ∃ p ∈ X, ∃ t ∈ X,
        z = pair i (pair p t) ∧ pair i t ∈ R) :=
    cut g.P g.B sep _ cv _ Expr.liftRel_ok box
  obtain ⟨D,md,r⟩ := q
  obtain ⟨a,ha,_⟩ := l 0
  have serial' : ∀ i ∈ omegaSet, ∀ p ∈ X, ∃ t ∈ X, pair i (pair p t) ∈ D := by
    intro i hi p hp
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨t,ht,j⟩ := l i
    have h := pair_mem_prod.mpr ⟨mem_omegaSet i,pair_mem_prod.mpr ⟨hp,ht⟩⟩
    exact ⟨t,ht,(r _ (g.P.down box h)).mpr ⟨h,_,mem_omegaSet _,_,hp,_,ht,rfl,j⟩⟩
  obtain ⟨u,mu,_,hu,s⟩ := g.U.dc X mx D md a ha serial'
  refine ⟨_,tail_mem sep rep mx mu hu,fun i => ?_⟩
  obtain ⟨_,_,_,_,_,_,e,t⟩ := ((r _ (g.P.down md (s i))).mp (s i)).2
  obtain ⟨rfl,k⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp k
  exact t

end IU13B.Search
