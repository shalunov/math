import IUAllBlocks
import IUAllDecide
import IUAllSquare
import IUAllHartogs

/-!
# Preservation at the internal successor of the carrier

Every internal subset of the forcing is too small for an injection
from the successor. This applies to every antichain and also to the
set of codes, in the carrier, for a countable sequence of antichains.
All the comparisons here use sets in the ground.
-/

set_option autoImplicit false
noncomputable section
namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open StreamOps

variable {M k : Z} (P : InternalForcing M) (hM : ModelsGround M)
  (B : BoundedOps M) (hw : wellOrderAxiom.Realize M [])

include B in
theorem chain_condition (hk : Successor M P.carrier k) (D : Z) (hd : D ∈ M)
    (sub : D ⊆ P.carrier) : ¬ ∃ F ∈ M, Inj k D F :=
  fun f => hk.2.2.1 (IU1081.Square.comp B hk.1 hd P.carrier_mem f
    (IU1081.Square.inclusion B hd P.carrier_mem sub))

def Row (A i D : Z) : Prop :=
  D ⊆ P.carrier ∧ (∀ p ∈ P.carrier, p ∈ D ↔ pair i p ∈ A) ∧
    (∀ p ∈ D, ∀ q ∈ D, ∀ r ∈ P.carrier,
      pair r p ∈ P.orderCode → pair r q ∈ P.orderCode → p = q) ∧
    ∀ p ∈ P.carrier, ∃ q ∈ D, ∃ r ∈ P.carrier,
      pair r p ∈ P.orderCode ∧ pair r q ∈ P.orderCode

/- The possible values are those witnessed on the maximal antichain rows.
An index and a condition determine at most one such value. -/
include hM B hw in
theorem antichain_bound (hk : Successor M P.carrier k)
    (h : ∀ s ∈ decideSentences, s.Realize M [])
    {G : Set P.Conditions} (hG : Generic P G) (hg : Counted (extension P G) k) :
    ∃ A ∈ M, (∀ i ∈ ZFSet.omega, ∃ D ∈ M, Row P A i D ∧ ¬ ∃ F ∈ M, Inj k D F) ∧
      ∃ F ∈ M, Inj k (prod ZFSet.omega P.carrier) F ∧ F ⊆ prod k A := by
  obtain ⟨R,hr,total,mono,single⟩ := decisions P hM B h hk.1 hG hg
  obtain ⟨A,ha,rows,cover⟩ := blocks P hM B hw hk.1 hr mono
  refine ⟨A,ha,?_,?_⟩
  · intro i hi
    obtain ⟨D,hd,r⟩ := rows i hi
    exact ⟨D,hd,r,chain_condition P B hk D hd r.1⟩
  let X := prod ZFSet.omega P.carrier
  have hx : X ∈ M := B.prod B.infinity P.carrier_mem
  let f := fun x z => z ∈ A ∧ pair x z ∈ R
  have hf := rel B hk.1 hx [A,R] (by simp [ha,hr])
    (both (member (arg 0) (arg 5)) (member (pack (arg 1) (arg 0)) (arg 6)) 0)
    (by decide) f (fun _ _ _ => Iff.rfl)
  have all : ∀ x ∈ k, ∃ z ∈ X, pair x z ∈ pairSep f k X := by
    intro x hxx
    obtain ⟨i,hi,p,hp,e⟩ := total _ hxx
    obtain ⟨q,hq,qa,⟨y,hy,eq⟩,r,hrr,rp,rq⟩ := cover _ hi _ hp ⟨x,hxx,e⟩
    have exy := single _ hi _ hrr _ hxx _ hy
      (mono _ hxx _ hi _ hp _ hrr rp e) (mono _ hy _ hi _ hq _ hrr rq eq)
    have hq' : pair i q ∈ X := pair_mem_prod.mpr ⟨hi,hq⟩
    exact ⟨_,hq',(mem_rel hxx hq').mpr ⟨qa,exy.symm ▸ eq⟩⟩
  have rev : ∀ z ∈ X, ∀ x ∈ k, ∀ y ∈ k,
      pair x z ∈ pairSep f k X → pair y z ∈ pairSep f k X → x = y := by
    intro z hz x hxx y hy e e'
    obtain ⟨i,hi,p,hp,rfl⟩ := mem_prod.mp hz
    exact single _ hi _ hp _ hxx _ hy ((mem_rel hxx hz).mp e).2 ((mem_rel hy hz).mp e').2
  obtain ⟨F,hF,inj,sub⟩ := select_injection P hM B hw hk.1 hx hf all rev
  refine ⟨F,hF,inj,?_⟩
  intro e he
  obtain ⟨x,hxx,z,_,rfl,hz,_⟩ := mem_pairSep.mp (sub he)
  exact pair_mem_prod.mpr ⟨hxx,hz⟩

include hM B hw in
theorem preserved (hk : Successor M P.carrier k)
    (size : ∃ F ∈ M, Inj (prod ZFSet.omega P.carrier) P.carrier F)
    (h : ∀ s ∈ decideSentences, s.Realize M [])
    {G : Set P.Conditions} (hG : Generic P G) : ¬ Counted (extension P G) k := by
  intro hg
  obtain ⟨_,_,_,F,hF,inj,_⟩ := antichain_bound P hM B hw hk h hG hg
  have hX := B.prod B.infinity P.carrier_mem
  exact chain_condition P B hk P.carrier P.carrier_mem (fun _ hy => hy)
    (IU1081.Square.comp B hk.1 hX P.carrier_mem ⟨F,hF,inj⟩ size)

end IU1081
