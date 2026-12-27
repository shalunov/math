import IU13BSeparation

/-! Pulling a second-stage dense-set name back to the triple order.
The atomic membership check refers to the real first forcing. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

def sndCode (b : Second) : Z := pair (width b.s.len) (pair (idOf b.s) (holds b.H))

theorem snd_bound {a b d : Z} (h : pair a b ∈ d) : b ∈ sUnion (sUnion d) :=
  mem_sUnion.mpr ⟨_,mem_sUnion.mpr ⟨_,h,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩

theorem snd_inj : Function.Injective sndCode := by
  rintro ⟨s,H⟩ ⟨t,J⟩ h
  obtain ⟨e,d⟩ := pair_inj.mp (pair_inj.mp h).2
  have a : s = t := id_inj e
  have b : H = J := by
    ext x
    rw [← holds_iff,← holds_iff x J]
    exact d ▸ Iff.rfl
  rw [a,b]

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E

def decide : Formula :=
  (fun (c o d z : Tm) => either (member z d)
    (Ab c fun q => implies (member (op q z) o) (negation (member q d))))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

def pull : Formula :=
  (fun (c o f t z : Tm) => exm fun a => exm fun b => exm fun w =>
    both (equal z (op a b)) (both (member (op b w) f) (forcesMem c o a w t)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5

theorem d_ok : decide.Scoped 4 := by decide
theorem p_ok : pull.Scoped 5 := by decide

end Form

theorem decide_set (B : ModelsGround M) (sep : Separates M) {G : Set P.Conditions}
    (hg : Generic P G) {D : Z} (hd : D ∈ M) :
    ∃ p ∈ G, p.val ∈ D ∨ ∀ q : P.Conditions, P.le q p → q.val ∉ D := by
  have cv : Params M [D,P.orderCode,P.carrier] :=
    cons (cons (cons (by simp [Params]) P.carrier_mem) P.order_mem) hd
  have cut' : DecisionFormula.Separate M P.carrier (fun z =>
      z ∈ D ∨ ∀ q ∈ P.carrier, pair q z ∈ P.orderCode → q ∉ D) :=
    cut P B sep _ cv _ Form.d_ok P.carrier_mem
  obtain ⟨J,hj,k⟩ := cut'
  have sub : J ⊆ P.carrier := fun _ h => ((k _ (P.down hj h)).mp h).1
  have dense (p : P.Conditions) : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ J := by
    by_cases h : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D
    · obtain ⟨q,l,r⟩ := h
      exact ⟨_,l,(k _ (P.down P.carrier_mem q.property)).mpr ⟨q.property,Or.inl r⟩⟩
    · exact ⟨p,P.refl p,(k _ (P.down P.carrier_mem p.property)).mpr
        ⟨p.property,Or.inr fun z hz l d => h ⟨⟨z,hz⟩,l,d⟩⟩⟩
  obtain ⟨p,a,m⟩ := hg.meets hj sub dense
  exact ⟨p,a,(((k _ (P.down hj m)).mp m).2).imp_right (fun h q => h _ q.property)⟩

def Pull (M C O F t z : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ w ∈ M, z = pair a b ∧ pair b w ∈ F ∧
    DecisionFormula.Member M C O a w t

theorem pull_name (P : InternalForcing M) (B : ModelsGround M) (sep : Separates M)
    {X τ : Z} (hx : X ∈ M) (ht : τ ∈ M) :
    ∃ D ∈ M, ∀ (a : P.Conditions) (b : Z), pair a.val b ∈ X →
      (pair a.val b ∈ D ↔ AtomicForcesMem P a (checkName P b) τ) := by
  have base := B.checkFragment P
  obtain ⟨F,hF,hcov⟩ := checkGraph P base (base.sUnion (base.sUnion hx))
  have cv : Params M [τ,F,P.orderCode,P.carrier] :=
    cons (cons (cons (cons (by simp [Params]) P.carrier_mem) P.order_mem) hF) ht
  have cut' : DecisionFormula.Separate M X (Pull M P.carrier P.orderCode F τ) :=
    cut P B sep _ cv _ Form.p_ok hx
  obtain ⟨D,hd,d⟩ := cut'
  refine ⟨_,hd,fun a b h => ?_⟩
  have m := P.down hx h
  obtain ⟨ma,mb⟩ := parts P m
  have corr := CheckFormula.correct P base.toGroundBase hcov.1
  have entry := (CheckFormula.entry P corr
    (CheckFormula.canonical P base.toGroundBase hcov)).2.2 b (snd_bound h)
  have hc := checkName_mem P base mb
  rw [d _ m,and_iff_right h,← DecisionFormula.member_iff P (B.eqFragment P) a hc ht]
  constructor
  · rintro ⟨u,_,v,_,w,_,e,f,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rwa [← (CheckFormula.entry P corr f).1]
  · exact fun r => ⟨_,ma,_,mb,_,hc,rfl,entry,r⟩

end IU13B.Factor
