import IU13BUniform

/-! The relation of first conditions that already cover a particular
stem's commitments and force its second code into a given name. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def offer : Formula :=
  (fun (c n x y z : Tm) => Eb c fun a => Eb n fun i => exm fun w => exm fun h =>
    let p := op a (op w (op i h))
    both (equal z (op a i)) (both (member p x) (member p y)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5

theorem offer_ok : offer.Scoped 5 := by decide
end Form

def Offers (P : InternalForcing M) (τ : Z) (p : P.Conditions) (i : Z) :=
  ∃ t : R, graph t.a = p.val ∧ idOf t.b.s = i ∧
    AtomicForcesMem P p (checkName P (sndCode t.b)) τ

theorem offers_mono (A : Assigned P) {p q : P.Conditions} {τ i : Z}
    (l : P.le q p) (h : Offers P τ p i) : Offers P τ q i := by
  obtain ⟨t,g,e,f⟩ := h
  obtain ⟨b,k⟩ := ((A.carrier _).mp q.property).2.2
  have ext : b.Ext t.a := graph_ext.mp (by rw [k,g]; exact (A.order _ _).mp l)
  exact ⟨⟨b,t.b,fun _ d => stronger ext (t.ok _ d)⟩,k,e,atomicForcesMem_mono l f⟩

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}
  {D : Z}

theorem offers_set (hc : carrier number (stock A B U V) ∈ M)
    (sep : Separates M) {τ : Z} (ht : τ ∈ M) :
    ∃ D ∈ M, Persistent P D ∧
      ∀ p : P.Conditions, ∀ i ∈ omegaSet, pair p.val i ∈ D ↔ Offers P τ p i := by
  let S := stock A B U V
  obtain ⟨Y,hy,u⟩ := pull_name P B sep hc ht
  have cv : Params M [Y,carrier number S,omegaSet,P.carrier] :=
    cons (cons (cons (cons (by simp [Params]) P.carrier_mem) U.omega_mem) hc) hy
  have box := (B.checkFragment P).prod P.carrier_mem U.omega_mem
  have cut' : DecisionFormula.Separate M (prod P.carrier omegaSet) (fun z =>
      ∃ a ∈ P.carrier, ∃ i ∈ omegaSet, ∃ w ∈ M, ∃ h ∈ M, z = pair a i ∧
        pair a (pair w (pair i h)) ∈ carrier number S ∧ pair a (pair w (pair i h)) ∈ Y) :=
    cut P B sep _ cv _ Form.offer_ok box
  obtain ⟨D,hd,d⟩ := cut'
  have spec (p : P.Conditions) (i : Z) (hi : i ∈ omegaSet) :
      pair p.val i ∈ D ↔ Offers P τ p i := by
    have m := pair_mem_prod.mpr ⟨p.property,hi⟩
    rw [d _ (P.down box m),and_iff_right m]
    constructor
    · rintro ⟨a,_,j,_,w,_,h,_,e,r,s⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      obtain ⟨t,v⟩ := mem_range.mp r
      obtain ⟨g,k⟩ := pair_inj.mp v
      have k' : sndCode t.val.b = pair w (pair i h) := k
      refine ⟨_,g,(pair_inj.mp (pair_inj.mp k).2).1,?_⟩
      rw [k']
      exact (u p _ r).mp s
    · rintro ⟨t,g,e,f⟩
      have l : t ∈ S.pool := show graph t.a ∈ P.carrier by rw [g]; exact p.property
      have j := @cpair S t l
      rw [g] at j
      have y := (u p _ j).mpr f
      obtain ⟨mw,mh⟩ := parts P (parts P (P.down hc j)).2
      subst i
      exact ⟨_,p.property,_,hi,_,mw,_,(parts P mh).2,rfl,j,y⟩
  refine ⟨_,hd,?_,spec⟩
  intro p q l i h
  have m := (pair_mem_prod.mp ((d _ (P.down hd h)).mp h).1).2
  exact (spec q i m).mpr (offers_mono A l ((spec p i m).mp h))

theorem all_offers (hc : carrier number (stock A B U V) ∈ M)
    (sep : Separates M) (hg : Generic P K) {τ : Z} (ht : τ ∈ M) :
    ∃ p ∈ K, ∀ i ∈ omegaSet, (∃ q ∈ K, Offers P τ q i) → Offers P τ p i := by
  obtain ⟨_,hd,l,s⟩ := offers_set hc sep ht
  obtain ⟨p,hp,h⟩ := uniform A B U sep hg hd l
  refine ⟨_,hp,?_⟩
  rintro i m ⟨q,k,w⟩
  exact (s p i m).mp (h i m ⟨q,k,(s q i m).mpr w⟩)

end IU13B.Factor
