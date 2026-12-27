import IU13BNamedSecond

/-! Project a dense set of triples below a specified triple.
Membership of the projection is proved by a membership formula. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def lower : Formula :=
  (fun (d o p a : Tm) => exm fun b =>
    both (member (op a b) d) (member (op (op a b) p) o))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

theorem lower_ok : lower.Scoped 4 := by decide
end Form

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}
  {D : Z}

theorem project_below (sep : Separates M) (hg : Generic P K)
    (hd : D ∈ M) (sub : D ⊆ carrier number (stock A B U V))
    (dense : ∀ p : (poset number P hc ho).Conditions,
      ∃ q : (poset number P hc ho).Conditions, (poset number P hc ho).le q p ∧ q.val ∈ D)
    (p : R) (k : Carries P K p.a) :
    ∃ q : R, Carries P K q.a ∧ q.Ext p ∧ code number q ∈ D := by
  let S := stock A B U V
  let Q := poset number P hc ho
  have hp : p ∈ S.pool := k.choose
  have m := P.down hc (in_carrier number hp)
  have cv : Params M [code number p,order number S,D] :=
    cons (cons (cons (by simp [Params]) hd) ho) m
  have cut' : DecisionFormula.Separate M P.carrier (fun a =>
      ∃ b ∈ M, pair a b ∈ D ∧ pair (pair a b) (code number p) ∈ order number S) :=
    cut P B sep _ cv _ Form.lower_ok P.carrier_mem
  obtain ⟨X,hX,v⟩ := cut'
  obtain ⟨a,ka,e⟩ := decide_set B sep hg hX
  rcases e with hit|avoid
  · obtain ⟨b,_,j,w⟩ := ((v _ (P.down hX hit)).mp hit).2
    obtain ⟨q,l⟩ := mem_range.mp (sub j)
    have f := carries_eq (a := q.val.a) ka (pair_inj.mp l).1
    rw [← l] at j w
    exact ⟨_,f,(order_iff number q.property hp).mp w,j⟩
  obtain ⟨_,kp⟩ := k
  obtain ⟨r,kr,ra,rp⟩ := hg.directed ka kp
  obtain ⟨b,_,eb⟩ := extract A kr
  have ext : b.Ext p.a := graph_ext.mp (by rw [eb]; exact (A.order _ _).mp rp)
  let t : R := ⟨b,p.b,fun _ h => stronger ext (p.ok _ h)⟩
  have ht : t ∈ S.pool := show graph b ∈ P.carrier by rw [eb]; exact r.property
  have l : t.Ext p := ⟨ext,Second.ext_refl _ _⟩
  obtain ⟨⟨_,h⟩,w,j⟩ := dense ⟨_,in_carrier number ht⟩
  obtain ⟨q,rfl⟩ := mem_range.mp h
  have d := (order_iff number q.property ht).mp w
  let i : P.Conditions := ⟨graph q.val.a,q.property⟩
  have ir : P.le i r := (A.order _ _).mpr (by rw [← eb]; exact graph_ext.mpr d.1)
  have mb := (parts P (P.down hc (@cpair S q.val q.property))).2
  exact (avoid i (P.trans ir ra)
    ((v _ (P.down P.carrier_mem i.property)).mpr ⟨i.property,_,mb,j,
      (order_iff number q.property hp).mpr (d.trans l)⟩)).elim

theorem section_dense (H : ModelsSeparation M) (sep : Separates M)
    (hg : Generic P K) (u : Align P K F)
    (hd : D ∈ M) (sub : D ⊆ carrier number (stock A B U V))
    (dense : ∀ p : (poset number P hc ho).Conditions,
      ∃ q : (poset number P hc ho).Conditions, (poset number P hc ho).le q p ∧ q.val ∈ D) :
    ∃ T ∈ extension P K, T ⊆ seconds (extension P K) ∧
      (∀ z, z ∈ T ↔ ∃ a ∈ K, pair a.val z ∈ D) ∧
      ∀ b, Allowed (extension P K) b →
        ∃ q, Allowed (extension P K) q ∧ q.Ext F b ∧ sndCode q ∈ T := by
  obtain ⟨τ,m,l,w⟩ := slice_name P B sep hd
  refine ⟨_,(mem_extension P K _).mpr ⟨τ,m,l,rfl⟩,?_,w K hg,?_⟩
  · intro z hz
    obtain ⟨a,k,h⟩ := (w K hg z).mp hz
    exact (carrier_equiv (A := A) (B := B) (U := U) (V := V) H hg u z).mpr ⟨a,k,sub h⟩
  · intro b hb
    obtain ⟨p,k,rfl⟩ := legal_to A B U H hg u hb
    obtain ⟨q,f,d,j⟩ := project_below sep hg hd sub dense p k
    refine ⟨q.b,legal_of B hg u (p := q) f,
      d.2.change (fun x h => (u.agree (p := p) k x h).symm),?_⟩
    obtain ⟨_,kq⟩ := f
    exact (w K hg _).mpr ⟨_,kq,j⟩

end IU13B.Factor
