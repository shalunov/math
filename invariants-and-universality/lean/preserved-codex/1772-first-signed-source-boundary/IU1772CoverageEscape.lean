import IU1772CoverageChoice
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! A missed source is witnessed inside the actual projected generics.
The second alternative bounds all possible fresh heights below a
single preparation condition from the preparation filter. -/

def BoundedBelow (P : InternalForcing M) (n t V x a : ZFSet.{u}) (p : P.Conditions) :=
  ∀ q : P.Conditions, P.le q p → ∀ z ∈ t, Window M n t V x z q.val → z ∈ a

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (hv : V ∈ M)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "U₀" => lifted W P Q₀ n t V
local notation "s₀" => stageInput W P Q₀ hn ht hk hv

theorem failure_witness (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
    (hx : x ∈ t) {G : Set (s₀).next.Conditions} (hG : Generic (s₀).next G)
    {Z : Code (s₀).next} (hz : ReadsTable (s₀).next (s₀).TagEvents Z)
    (missing : x ∉ imageDomain t (Z.get G)) :
    let Ga := (s₀).prefixFilter G
    let Gp := front W P Q₀ Ga
    SettlementFailure W P hn ht hy V Ga x K ∨
    ∃ p ∈ Gp, ∃ a ∈ M, a ⊆ t ∧ SmallIn M n a ∧ BoundedBelow P n t V x a p := by
  intro Ga Gp
  let d := s₀
  obtain ⟨r,hr,avoid⟩ := (d.missed_iff hG hz hx).mp missing
  obtain ⟨v,vm,g,gs,er,leg⟩ := mem_pairSep.mp r.property
  have m : pair v g ∈ d.next.carrier := er ▸ r.property
  have miss : ¬ Uses t ∅ x g := avoid _ _ m (by rw [← er]; exact d.next.refl r)
  have mv : (⟨v,vm⟩ : (A₀).Conditions) ∈ Ga := ⟨g,r,hr,er⟩
  obtain ⟨s,hs,sv,cases⟩ := settle_or_fail W P hn ht hy (K := K) d.guest
    (short_iff.mp gs).2.1 hx (d.generic hG) mv
  obtain ⟨ms,ls⟩ := d.lift_prefix m s.property sv
  rcases cases with success|failure
  · right
    obtain ⟨p,hp,a,f,hf,es⟩ := decompose W P hn ht hy s.property
    have vm' : pair p (pair a f) ∈ C₀ := pair_mem_prod.mpr ⟨hp,hf⟩
    obtain ⟨sub,am,sm,_⟩ := (first_iff hy).mp hf
    refine ⟨⟨p,hp⟩,⟨_,hf,s,hs,es⟩,a,am,sub,sm,?_⟩
    intro q le z zt win
    obtain ⟨lt,j,jt,idx,event⟩ := win
    by_contra fresh
    rw [es] at ms ls success
    obtain ⟨cover,dec⟩ := (settled_iff W P hn ht hy vm').mp success
    obtain ⟨u,b,mb,bl,used⟩ := source_step W P hn ht hy hk hv hd dn hi reg hx ms miss cover dec
      q.property le zt fresh lt jt idx event
    have lr : pair (pair (pair p (pair a f)) g) r.val ∈ d.next.orderCode := by
      rw [er]
      exact ls
    exact avoid u b mb (d.next.trans (p := ⟨_,mb⟩) (q := ⟨_,ms⟩) (r := r) bl lr) ⟨z,zt,used⟩
  · exact .inl ⟨g,gs,s,hs,(d.carrier.mp ms).2.2,miss,failure⟩

theorem bound_traces (B : GroundZF M) (H : Code P)
    {G : Set P.Conditions} (hG : Generic P G) {r : P.Conditions} (hr : r ∈ G)
    (small : BoundedBelow P n t (heights P B ht H) x a r) :
    ∀ z ∈ t, x ∈ z → ∀ j ∈ t, Index M n t x j →
      TraceAt (extension P G) t (H.get G) j z → z ∈ a := by
  intro z hz lt j hj idx tr
  obtain ⟨q,hq,ev⟩ := ((heights_read P B ht H).2.2 G hG j hj z hz).mpr tr
  obtain ⟨w,_,wr,wq⟩ := hG.directed hr hq
  have tt := (ground_space P B).prod ht ht
  have xy := pair_mem_prod.mpr ⟨hj,hz⟩
  have m := (Code.args_names (Code.old B P ht) H).more
    (checkName_mem P (B.basic.checkFragment P) (P.down tt xy)) (hereditary_checkName P _)
  exact small w wr z hz ⟨lt,j,hj,idx,rel_pair.mpr ⟨xy,w.property,
    force_mono B (traceFormula (ground_space P B)).code m wq (rel_pair.mp ev).2.2⟩⟩

end MixedBV.Ground.Relative.Native.Signed
end
