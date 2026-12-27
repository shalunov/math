import IU13BEnumerate

/-! Separation of the old witnesses to failure of predensity. A common
lower bound can use the union of just the two finite commitment sets. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


def Dom (a : Assignment) (b : Second) := ∀ x ∈ b.H, a.val x ≠ none
def Agree (F : C → C) (b c : Second) := ∃ t : Second, t.Ext F b ∧ t.Ext F c
def Meet (X O a b c : Z) :=
  ∃ z ∈ X, pair z (pair a b) ∈ O ∧ pair z (pair a c) ∈ O

theorem domain_iff {S : Stock} {a : Assignment} (m : a ∈ S.A) {b : Second} :
    pair (graph a) (sndCode b) ∈ carrier number S ↔ Dom a b := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := mem_range.mp h
    obtain ⟨x,y⟩ := pair_inj.mp e
    rw [← graph_inj x,← snd_inj y]
    exact p.val.ok
  · exact fun h => @cpair S ⟨a,b,h⟩ m

theorem meet_iff {S : Stock} {a : Assignment} (m : a ∈ S.A)
    {b c : Second} (l : Dom a b) (r : Dom a c) :
    Meet (carrier number S) (order number S) (graph a) (sndCode b) (sndCode c) ↔
      Agree a.total b c := by
  classical
  let p : R := ⟨a,b,l⟩
  let q : R := ⟨a,c,r⟩
  have hp : p ∈ S.pool := m
  have hq : q ∈ S.pool := m
  constructor
  · rintro ⟨z,h,x,y⟩
    obtain ⟨t,rfl⟩ := mem_range.mp h
    exact ⟨_,((order_iff number t.property hp).mp x).2,((order_iff number t.property hq).mp y).2⟩
  · rintro ⟨t,x,y⟩
    let v : R := ⟨a,⟨t.s,b.H ∪ c.H⟩,fun z h => (Finset.mem_union.mp h).elim (l z) (r z)⟩
    have hv : v ∈ S.pool := m
    exact ⟨_,in_carrier number hv,(order_iff number hv hp).mpr
        ⟨First.ext_id _,x.1,Finset.subset_union_left,x.2.2⟩,
      (order_iff number hv hq).mpr ⟨First.ext_id _,y.1,Finset.subset_union_right,y.2.2⟩⟩

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def bad : Formula :=
  (fun (x o y a : Tm) => exm fun b =>
    both (member (op a b) x) (Ab y fun c => both (member (op a c) x)
      (negation (Eb x fun z => both (member (op z (op a b)) o) (member (op z (op a c)) o)))))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

theorem bad_ok : bad.Scoped 4 := by decide
end Form

def Fails (a : Assignment) (Y : Z) :=
  Covers a Y ∧ ∃ b, Dom a b ∧ ∀ c, sndCode c ∈ Y → ¬ Agree a.total b c

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {K : Set P.Conditions} {F : C → C}

theorem failures (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (sep : Separates M)
    {W Y : Z} (hy : Y ∈ M) (sub : Y ⊆ seconds W) :
    ∃ D ∈ M, ∀ a : Assignment, graph a ∈ P.carrier → (graph a ∈ D ↔ Fails a Y) := by
  let S := stock A B U V
  let X := carrier number S
  let O := order number S
  have cv : Params M [Y,O,X] := cons (cons (cons (by simp [Params]) hc) ho) hy
  have cut' : DecisionFormula.Separate M P.carrier (fun a =>
      ∃ b ∈ M, pair a b ∈ X ∧ ∀ c ∈ Y, pair a c ∈ X ∧ ¬ Meet X O a b c) :=
    cut P B sep _ cv _ Form.bad_ok P.carrier_mem
  obtain ⟨D,hd,d⟩ := cut'
  refine ⟨_,hd,fun a ha => ?_⟩
  have m : a ∈ S.A := ha
  rw [d _ (P.down P.carrier_mem ha),and_iff_right ha]
  constructor
  · rintro ⟨b,_,l,r⟩
    obtain ⟨t,e⟩ := mem_range.mp l
    have f : sndCode t.val.b = b := (pair_inj.mp e).2
    subst b
    have cov : Covers a Y := fun _ h => (domain_iff m).mp (r _ h).1
    have v := (domain_iff m).mp l
    exact ⟨cov,_,v,fun _ h k => (r _ h).2 ((meet_iff m v (cov _ h)).mpr k)⟩
  · rintro ⟨cov,b,l,r⟩
    have v := (domain_iff m).mpr l
    refine ⟨_,(parts P (P.down hc v)).2,v,fun z hz => ?_⟩
    obtain ⟨c,rfl⟩ := mem_range.mp (sub hz)
    exact ⟨(domain_iff m).mpr (cov _ hz),fun j => r _ hz ((meet_iff m l (cov _ hz)).mp j)⟩

end IU13B.Factor
