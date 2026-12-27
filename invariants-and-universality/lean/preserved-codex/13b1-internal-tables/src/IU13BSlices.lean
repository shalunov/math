import IU13BDenseNames

/-! A uniform ground name for the section of a ground relation along
the first generic. This also works when the relation is the triple
carrier, a ground dense subset or the synchronized comparison relation. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}


namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def slice : Formula :=
  (fun (d f c z : Tm) => Eb c fun a => exm fun b => exm fun w =>
    both (equal z (op w a)) (both (member (op b w) f) (member (op a b) d)))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

theorem slice_ok : slice.Scoped 4 := by decide
end Form

theorem slice_name (P : InternalForcing M) (B : ModelsGround M) (sep : Separates M)
    {D : Z} (hd : D ∈ M) :
    ∃ τ ∈ M, HereditaryName P τ ∧
      ∀ K : Set P.Conditions, Generic P K → ∀ b,
        b ∈ val P K τ ↔ ∃ a ∈ K, pair a.val b ∈ D := by
  have base := B.checkFragment P
  obtain ⟨F,hF,cov⟩ := checkGraph P base (base.sUnion (base.sUnion hd))
  have corr := CheckFormula.correct P base.toGroundBase cov.1
  have entry := (CheckFormula.entry P corr (CheckFormula.canonical P base.toGroundBase cov)).2.2
  have cv : Params M [P.carrier,F,D] :=
    cons (cons (cons (by simp [Params]) hd) hF) P.carrier_mem
  let X := prod (sUnion (sUnion F)) P.carrier
  have hx : X ∈ M := base.prod (base.sUnion (base.sUnion hF)) P.carrier_mem
  have cut' : DecisionFormula.Separate M X (fun z =>
      ∃ a ∈ P.carrier, ∃ b ∈ M, ∃ w ∈ M, z = pair w a ∧ pair b w ∈ F ∧ pair a b ∈ D) :=
    cut P B sep _ cv _ Form.slice_ok hx
  obtain ⟨τ,hτ,h⟩ := cut'
  have get {z} (hz : z ∈ τ) : ∃ (a : P.Conditions) (b : Z),
      z = pair (checkName P b) a.val ∧ pair a.val b ∈ D := by
    obtain ⟨a,ha,b,_,w,_,e,f,d⟩ := ((h _ (P.down hτ hz)).mp hz).2
    exact ⟨⟨_,ha⟩,b,by rw [e,(CheckFormula.entry P corr f).1],d⟩
  refine ⟨_,hτ,(hereditaryName_iff P τ).mpr ?_,fun K kg b => ?_⟩
  · intro z hz
    obtain ⟨a,y,e,_⟩ := get hz
    exact ⟨_,a,e,hereditary_checkName P y⟩
  rw [mem_val]
  constructor
  · rintro ⟨σ,p,k,hp,rfl⟩
    obtain ⟨a,y,e,d⟩ := get k
    obtain ⟨rfl,l⟩ := pair_inj.mp e
    rw [val_checkName P K kg.nonempty]
    exact ⟨p,hp,by rw [l]; exact d⟩
  · rintro ⟨p,hp,d⟩
    have f := entry b (snd_bound d)
    have w := snd_bound f
    have m := pair_mem_prod.mpr ⟨w,p.property⟩
    refine ⟨_,p,(h _ (P.down hx m)).mpr ⟨m,p.val,p.property,b,
      (parts P (P.down hd d)).2,_,(parts P (P.down hF f)).2,rfl,f,d⟩,hp,?_⟩
    exact (val_checkName P K kg.nonempty _).symm

end IU13B.Factor
