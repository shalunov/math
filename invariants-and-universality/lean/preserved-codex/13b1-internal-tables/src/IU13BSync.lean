import IU13BSlices

/-! Restrict comparisons in a coded preorder to those with the same
first coordinate, then form a name for their quotient. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def sync : Formula :=
  (fun (o z : Tm) => exm fun a => exm fun b => exm fun c =>
    both (equal z (op a (op b c))) (member (op (op a b) (op a c)) o))
    (bound 0) (bound 1) 2

theorem sync_ok : sync.Scoped 2 := by decide
end Form

theorem sync_name (P Q : InternalForcing M) (B : ModelsGround M) (sep : Separates M) :
    ∃ τ ∈ M, HereditaryName P τ ∧
      ∀ K : Set P.Conditions, Generic P K → ∀ z,
        z ∈ val P K τ ↔ ∃ a ∈ K, ∃ b c, z = pair b c ∧
          pair (pair a.val b) (pair a.val c) ∈ Q.orderCode := by
  have base := B.checkFragment P
  let Y := sUnion (sUnion Q.carrier)
  have hy : Y ∈ M := base.sUnion (base.sUnion Q.carrier_mem)
  let X := prod P.carrier (prod Y Y)
  have hx : X ∈ M := base.prod P.carrier_mem (base.prod hy hy)
  have cv : Params M [Q.orderCode] := cons (by simp [Params]) Q.order_mem
  have cut' : DecisionFormula.Separate M X (fun z =>
      ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, z = pair a (pair b c) ∧
        pair (pair a b) (pair a c) ∈ Q.orderCode) :=
    cut P B sep _ cv _ Form.sync_ok hx
  obtain ⟨D,hd,d⟩ := cut'
  obtain ⟨τ,hτ,k,u⟩ := slice_name P B sep hd
  refine ⟨τ,hτ,k,fun K hg z => ?_⟩
  rw [u K hg z]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro l
    obtain ⟨p,_,b,_,c,_,e,o⟩ := ((d _ (P.down hd l)).mp l).2
    obtain ⟨rfl,f⟩ := pair_inj.mp e
    exact ⟨b,c,f,o⟩
  · rintro ⟨b,c,rfl,o⟩
    obtain ⟨h,k'⟩ := pair_mem_prod.mp (Q.order_sub o)
    have hb : b ∈ Y := snd_bound h
    have hc : c ∈ Y := snd_bound k'
    have l := pair_mem_prod.mpr ⟨a.property,pair_mem_prod.mpr ⟨hb,hc⟩⟩
    exact (d _ (P.down hx l)).mpr ⟨l,_,P.down P.carrier_mem a.property,_,
      P.down hy hb,_,P.down hy hc,rfl,o⟩

end IU13B.Factor
