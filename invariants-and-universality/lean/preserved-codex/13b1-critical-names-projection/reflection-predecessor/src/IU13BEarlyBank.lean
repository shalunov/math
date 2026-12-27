import IU13BEarlySequence

/-! From two arbitrary names in the earlier order to a paired sequence
name in that very order. The tables are built by atomic forcing before
either of the two generic filters in the agreement argument is chosen. -/
noncomputable section
namespace IU13B.Early
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Internal
open IU13B.Factor IU13B.Height ZFSet
variable {M : Z} {P : InternalForcing M} {X Y τ σ : Z} {x y : Index → C}

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
def transpose : Formula :=
  (fun (D U c z : Tm) => Eb U fun u => Eb c fun p =>
    both (equal z (op u p)) (member (op p u) D)) (bound 0) (bound 1) (bound 2) (bound 3) 4
theorem transpose_ok : transpose.Scoped 4 := by decide
end Form

theorem slot_decisions (s : Ground) (sep : Separates s.M)
    (m : range idx ∈ s.M) (mt : τ ∈ s.M) :
    ∃ X ∈ s.M, ∀ G, Generic s.P G → Slots (val s.P G τ) (reads s.P G X) := by
  let U := prod (range idx) omegaSet
  have b := s.B.checkFragment s.P
  have mu : U ∈ s.M := b.prod m s.U.omega_mem
  obtain ⟨D,md,d⟩ := pull_name s.P s.B sep (b.prod s.P.carrier_mem mu) mt
  have cv : Params s.M [s.P.carrier,U,D] :=
    cons (cons (cons (by simp [Params]) md) mu) s.P.carrier_mem
  have mt' := b.prod mu s.P.carrier_mem
  have cut' : DecisionFormula.Separate s.M (prod U s.P.carrier)
      (fun z => ∃ u ∈ U, ∃ p ∈ s.P.carrier, z = pair u p ∧ pair p u ∈ D) :=
    cut s.P s.B sep _ cv _ Form.transpose_ok mt'
  obtain ⟨X,mx,t⟩ := cut'
  refine ⟨X,mx,fun G hg i n => ?_⟩
  have slot : pair (idx i) (digit n) ∈ U :=
    pair_mem_prod.mpr ⟨mem_range.mpr ⟨i,rfl⟩,mem_omegaSet n⟩
  have truth := ground_atomic_mem s.P s.B hg
    (checkName_mem s.P b (s.P.down mu slot)) mt
  rw [val_checkName s.P G hg.nonempty] at truth
  rw [reads_at,truth]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  have e := pair_mem_prod.mpr ⟨slot,p.property⟩
  rw [← d p _ (pair_mem_prod.mpr ⟨p.property,slot⟩),t _ (s.P.down mt' e),and_iff_right e]
  constructor
  · rintro ⟨u,_,q,_,eq,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact h
  · exact fun h => ⟨_,slot,_,p.property,rfl,h⟩

theorem slots_unique (h : Slots X x) (k : Slots X y) : x = y := by
  funext i n
  exact Bool.eq_iff_iff.mpr ((h i n).trans (k i n).symm)

theorem paired_name (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) (mt : τ ∈ s.M) (mu : σ ∈ s.M) :
    ∃ ν ∈ s.M, HereditaryName s.P ν ∧ ∀ G, Generic s.P G →
      ∀ x y, Slots (val s.P G τ) x → Slots (val s.P G σ) y →
        val s.P G ν = sequenceSet x y := by
  obtain ⟨X,mx,l⟩ := slot_decisions s sep m mt
  obtain ⟨Y,my,r⟩ := slot_decisions s sep m mu
  obtain ⟨mv,hv,t⟩ := sequence_name s sep rep m mx my
  refine ⟨_,mv,hv,fun G hg a b ha hb => ?_⟩
  rw [slots_unique ha (l G hg),slots_unique hb (r G hg)]
  exact t G hg

theorem sequence_mem_of_values (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) {G : Set s.P.Conditions} (hg : Generic s.P G)
    (mx : X ∈ extension s.P G) (my : Y ∈ extension s.P G)
    (hx : Slots X x) (hy : Slots Y y) : sequenceSet x y ∈ extension s.P G := by
  obtain ⟨τ,mt,_,rfl⟩ := (mem_extension _ _ _).mp mx
  obtain ⟨σ,mu,_,rfl⟩ := (mem_extension _ _ _).mp my
  obtain ⟨ν,mv,hv,t⟩ := paired_name s sep rep m mt mu
  exact (mem_extension _ _ _).mpr ⟨ν,mv,hv,(t G hg x y hx hy).symm⟩

end IU13B.Early
