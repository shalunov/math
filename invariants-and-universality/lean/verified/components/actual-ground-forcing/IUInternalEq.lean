import IUCheckGround

/-!
# Internal definition of atomic equality

Use the positive operator obtained by inlining the membership clause of the joint
recursion. A certificate R is a relation contained in its image under that operator.
The assertion that a triple has a certificate in M is a single first-order formula.
All unbounded quantifiers below are interpreted on M and the pair terms are
Kuratowski pairs. Computations with external ranks occur exclusively in proofs.

On a transitive set A in M separate all certified triples from C × (A × A).
This relation is itself a certificate. If the recursion holds at a new triple
using already certified children, adjoining this single triple gives another
certificate in M. Soundness follows by the same rank induction.
-/

set_option autoImplicit false
namespace IUActualGroundForcing

universe u
open ZFSet

namespace EqFormula

def Side (M C O R p a b : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ r ∈ C, pair x r ∈ a →
    ∀ q ∈ C, pair q p ∈ O → pair q r ∈ O →
    ∀ w ∈ C, pair w q ∈ O →
    ∃ s ∈ C, ∃ y ∈ M, ∃ t ∈ C, pair s w ∈ O ∧ pair y t ∈ b ∧
      pair s t ∈ O ∧ pair s (pair x y) ∈ R

def Post (M C O R : ZFSet.{u}) : Prop :=
  ∀ p ∈ C, ∀ a ∈ M, ∀ b ∈ M, pair p (pair a b) ∈ R →
    Side M C O R p a b ∧ Side M C O R p b a

def Forced (M C O p a b : ZFSet.{u}) : Prop :=
  ∃ R ∈ M, Post M C O R ∧ pair p (pair a b) ∈ R

def Certified (M C O A z : ZFSet.{u}) : Prop :=
  ∃ p ∈ C, ∃ a ∈ A, ∃ b ∈ A, z = pair p (pair a b) ∧ Forced M C O p a b

/-- Satisfaction of Separation for just the formula given above. -/
def Separation (M : ZFSet.{u}) : Prop :=
  ∀ C ∈ M, ∀ O ∈ M, ∀ A ∈ M, ∀ D ∈ M,
  ∃ R ∈ M, ∀ z ∈ M, z ∈ R ↔ z ∈ D ∧ Certified M C O A z

end EqFormula

structure EqFragment (M : ZFSet.{u}) : Prop extends CheckFragment M where
  certificates : EqFormula.Separation M

open EqFormula

variable {M : ZFSet.{u}} (P : InternalForcing M)

namespace EqFormula

private theorem child_in {A a x r : ZFSet.{u}}
    (tr : ∀ y ∈ A, ∀ z ∈ y, z ∈ A) (ha : a ∈ A) (hx : pair x r ∈ a) : x ∈ A :=
  tr _ (tr _ (tr a ha _ hx) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)

private theorem map_side {C O R S p a b : ZFSet.{u}}
    (h : Side M C O R p a b)
    (f : ∀ s ∈ C, ∀ x ∈ M, ∀ y ∈ M, ∀ r ∈ C, ∀ t ∈ C, pair x r ∈ a →
      pair y t ∈ b → pair s (pair x y) ∈ R → pair s (pair x y) ∈ S) :
    Side M C O S p a b := by
  intro x hx r hr hx' q hq hqp hqr w hw hwq
  obtain ⟨s,hs,y,hy,t,ht,hsw,hy',hst,hR⟩ := h x hx r hr hx' q hq hqp hqr w hw hwq
  exact ⟨s,hs,y,hy,t,ht,hsw,hy',hst,f s hs x hx y hy r hr t ht hx' hy' hR⟩

private theorem add_one {C O R p a b : ZFSet.{u}}
    (post : Post M C O R) (ab : Side M C O R p a b) (ba : Side M C O R p b a) :
    Post M C O (R ∪ {pair p (pair a b)}) := by
  intro q hq x hx y hy hz
  have sides : Side M C O R q x y ∧ Side M C O R q y x := by
    rcases mem_union.mp hz with old | new
    · exact post q hq x hx y hy old
    obtain ⟨rfl,e⟩ := pair_inj.mp (mem_singleton.mp new)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ab,ba⟩
  exact ⟨map_side sides.1 fun _ _ _ _ _ _ _ _ _ _ _ _ h => mem_union.mpr (.inl h),
    map_side sides.2 fun _ _ _ _ _ _ _ _ _ _ _ _ h => mem_union.mpr (.inl h)⟩

private theorem certified_relation (B : EqFragment M) {A : ZFSet.{u}} (hA : A ∈ M)
    (tr : ∀ y ∈ A, ∀ z ∈ y, z ∈ A) :
    ∃ R ∈ M, Post M P.carrier P.orderCode R ∧
      ∀ p ∈ P.carrier, ∀ a ∈ A, ∀ b ∈ A, Forced M P.carrier P.orderCode p a b →
        pair p (pair a b) ∈ R := by
  have hD := B.prod P.carrier_mem (B.prod hA hA)
  obtain ⟨R,hR,spec⟩ := B.certificates _ P.carrier_mem _ P.order_mem _ hA _ hD
  have put : ∀ p ∈ P.carrier, ∀ a ∈ A, ∀ b ∈ A, Forced M P.carrier P.orderCode p a b →
      pair p (pair a b) ∈ R := by
    intro p hp a ha b hb h
    have hd := pair_mem_prod.mpr ⟨hp, pair_mem_prod.mpr ⟨ha,hb⟩⟩
    exact (spec _ (P.down hD hd)).mpr ⟨hd,p,hp,a,ha,b,hb,rfl,h⟩
  refine ⟨R,hR,?_,put⟩
  intro p hp a ha b hb h
  obtain ⟨_,_,_,x,hx,y,hy,e,S,hS,post,he⟩ := (spec _ (P.down hR h)).mp h
  obtain ⟨rfl,e'⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
  obtain ⟨ab,ba⟩ := post _ hp _ ha _ hb he
  exact ⟨map_side ab fun s hs u _ v _ _ _ _ _ hu hv hS' =>
      put s hs u (child_in tr hx hu) v (child_in tr hy hv) ⟨S,hS,post,hS'⟩,
    map_side ba fun s hs u _ v _ _ _ _ _ hu hv hS' =>
      put s hs u (child_in tr hy hu) v (child_in tr hx hv) ⟨S,hS,post,hS'⟩⟩

end EqFormula

namespace EqFormula

private def Below (a b : ZFSet.{u}) : Prop :=
  ∀ (x y : ZFSet.{u}) (r t s : P.Conditions), pair x r.val ∈ a → pair y t.val ∈ b →
    (Forced M P.carrier P.orderCode s.val x y ↔ AtomicForcesEq P s x y)

private def ExternalSide (p : P.Conditions) (a b : ZFSet.{u}) : Prop :=
  ∀ (x : ZFSet.{u}) (r : P.Conditions), pair x r.val ∈ a →
    ∀ q : P.Conditions, P.le q p → P.le q r → AtomicForcesMem P q x b

private theorem sound_side {a b R : ZFSet.{u}} {p : P.Conditions}
    (ha : a ∈ M) (ih : Below P a b) (hR : R ∈ M) (post : Post M P.carrier P.orderCode R)
    (h : Side M P.carrier P.orderCode R p.val a b) : ExternalSide P p a b := by
  intro x r hx q hqp hqr w hwq
  obtain ⟨s,hs,y,_,t,ht,hsw,hy,hst,he⟩ :=
    h x (P.child_mem ha hx) _ r.property hx _ q.property hqp hqr _ w.property hwq
  exact ⟨⟨s,hs⟩,y,⟨t,ht⟩,hsw,hy,hst,
    (ih x y r ⟨t,ht⟩ ⟨s,hs⟩ hx hy).mp ⟨R,hR,post,he⟩⟩

private theorem complete_side {a b A R : ZFSet.{u}} {p : P.Conditions}
    (hb : b ∈ M) (ih : Below P a b) (haA : a ∈ A) (hbA : b ∈ A)
    (tr : ∀ y ∈ A, ∀ z ∈ y, z ∈ A)
    (put : ∀ s ∈ P.carrier, ∀ x ∈ A, ∀ y ∈ A, Forced M P.carrier P.orderCode s x y →
      pair s (pair x y) ∈ R)
    (h : ExternalSide P p a b) : Side M P.carrier P.orderCode R p.val a b := by
  intro x _ r hr hx q hq hqp hqr w hw hwq
  obtain ⟨s,y,t,hsw,hy,hst,he⟩ := h x ⟨r,hr⟩ hx ⟨q,hq⟩ hqp hqr ⟨w,hw⟩ hwq
  exact ⟨_,s.property,y,P.child_mem hb hy,_,t.property,hsw,hy,hst,
    put _ s.property x (child_in tr haA hx) y (child_in tr hbA hy)
      ((ih x y ⟨r,hr⟩ t s hx hy).mpr he)⟩

private theorem step (B : EqFragment M) {a b : ZFSet.{u}} (p : P.Conditions)
    (ha : a ∈ M) (hb : b ∈ M) (ih : Below P a b) (ih' : Below P b a) :
    Forced M P.carrier P.orderCode p.val a b ↔ AtomicForcesEq P p a b := by
  rw [atomicForcesEq_iff]
  constructor
  · rintro ⟨R,hR,post,he⟩
    obtain ⟨ab,ba⟩ := post _ p.property _ ha _ hb he
    exact ⟨sound_side P ha ih hR post ab, sound_side P hb ih' hR post ba⟩
  · rintro ⟨ab,ba⟩
    obtain ⟨A,hA,hab,tr⟩ := transitiveCover P B.toCheckFragment (B.upair ha hb)
    have haA := tr _ hab a (mem_insert _ _)
    have hbA := tr _ hab b (mem_pair.mpr (.inr rfl))
    obtain ⟨R,hR,post,put⟩ := certified_relation P B hA tr
    have hab' := complete_side P hb ih haA hbA tr put ab
    have hba' := complete_side P ha ih' hbA haA tr put ba
    have base := B.toGroundBase
    have htriple := base.pair (P.down P.carrier_mem p.property) (base.pair ha hb)
    exact ⟨_,base.union hR (base.singleton htriple),add_one post hab' hba',
      mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩

end EqFormula

/-- Absoluteness of the internal formula for the actual well-founded recursion.
No external assignment, rank or filter occurs in the formula. -/
theorem internalEq_iff (B : EqFragment M) (p : P.Conditions) {σ τ : ZFSet.{u}}
    (hσ : σ ∈ M) (hτ : τ ∈ M) :
    EqFormula.Forced M P.carrier P.orderCode p.val σ τ ↔ AtomicForcesEq P p σ τ := by
  let height : ZFSet.{u} × ZFSet.{u} → Ordinal.{u} := fun v => max v.1.rank v.2.rank
  have wf := InvImage.wf height wellFounded_lt
  refine wf.induction (C := fun v => ∀ s : P.Conditions, v.1 ∈ M → v.2 ∈ M →
    (Forced M P.carrier P.orderCode s.val v.1 v.2 ↔ AtomicForcesEq P s v.1 v.2))
    (σ,τ) ?_ p hσ hτ
  rintro ⟨a,b⟩ ih s ha hb
  refine EqFormula.step P B s ha hb ?_ ?_
  · intro x y r t w hx hy
    exact ih (x,y) (max_lt ((child_rank hx).trans_le (le_max_left a.rank b.rank))
      ((child_rank hy).trans_le (le_max_right a.rank b.rank))) w
      (P.child_mem ha hx) (P.child_mem hb hy)
  · intro x y r t w hx hy
    exact ih (x,y) (max_lt ((child_rank hx).trans_le (le_max_right a.rank b.rank))
      ((child_rank hy).trans_le (le_max_left a.rank b.rank))) w
      (P.child_mem hb hx) (P.child_mem ha hy)

end IUActualGroundForcing
