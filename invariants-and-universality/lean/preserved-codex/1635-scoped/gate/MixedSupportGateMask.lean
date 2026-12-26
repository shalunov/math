import MixedSupportGateBank
import MixedLocalOrder

/-! The ordinal masks use genuine deciding antichains on proper
prefixes. The support estimate adapts the user-supplied Marks and Transfer
proofs to the original §16.3.5 entries and cuts. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "Q" => Prep θ ν
local notation "B" => PosetRO Q
local notation "Atom" => ExactAtom V
local notation "R" => Data θ ν
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

/-- All original host vertices lie below the bound and every signed
atom survives the strict station cut of its own coordinate. -/
def Mark (H : T → V → V → B) (g : Data θ ν) (v : V) : B :=
  (⨅ x : g.graph.vertices, by classical exact if x.val < v then (⊤ : B) else ⊥) ⊓
    ⨅ a : g.entries, strictNamedStationCut (H a.val.1) a.val.2.targetVertex v

theorem mark_total (hν : ν.IsRegular) (H : T → V → V → B)
    (hH : ∀ t x, (⨆ z, namedCrossingHeight (H t) x z) = ⊤)
    (g : Data θ ν) : (⨆ v, Mark H g v) = ⊤ := by
  classical
  have hτ := isRegular_succ hν.aleph0_le
  have hCof : Order.cof V = succ ν := DeltaCount.stage_cof hτ
  have : Nonempty V := mk_ne_zero_iff.1 (by
    rw [show #V = succ ν from mk_ord_toType _]
    exact (aleph0_pos.trans_le hτ.aleph0_le).ne')
  have : NoMaxOrder V := (noTopOrder_iff_noMaxOrder V).1 (Order.one_lt_cof_iff.1
    ((one_lt_aleph0.trans_le hτ.aleph0_le).trans_eq hCof.symm))
  apply top_unique
  apply le_of_positive_dense
  intro p _
  let F (a : g.entries) := namedCrossingHeight (H a.val.1) a.val.2.targetVertex
  obtain ⟨q,hq,f,hf⟩ := ro_decide_short ν (coherent_rows_closed_short hν) g.small F p
    (fun a => by unfold F; rw [hH]; exact le_top)
  have hSmall : #(g.graph.vertices ∪ range f : Set V) < ν :=
    (mk_union_le _ _).trans_lt
      (add_lt_of_lt hν.aleph0_le g.graph.small (mk_range_le.trans_lt g.small))
  obtain ⟨b,hb⟩ : BddAbove (g.graph.vertices ∪ range f) := BddAbove.of_not_isCofinal
    (fun hc => ((hSmall.trans (lt_succ ν)).trans_eq hCof.symm).not_ge (Order.cof_le hc))
  obtain ⟨v,hv⟩ := exists_gt b
  refine ⟨q,hq,(condition_le_iff _ _).1 (le_iSup_of_le v ?_)⟩
  unfold Mark
  apply le_inf
  · apply le_iInf
    intro x
    rw [ite_eq_left ((hb (Or.inl x.property)).trans_lt hv)]
    exact le_top
  · apply le_iInf
    intro a
    apply (hf a).trans
    have hfv : f a < v := (hb (Or.inr (mem_range_self a))).trans_lt hv
    unfold F namedCrossingHeight
    split
    · rename_i hx
      exact iSup_le (fun e => strictNamedStationCut_witness _ e _ _ _ hx hfv)
    · exact bot_le

theorem mark_mono (H : T → V → V → B) (g : Data θ ν) {v w : V} (h : v ≤ w) :
    Mark H g v ≤ Mark H g w := by
  classical
  unfold Mark
  apply inf_le_inf
  · apply iInf_mono
    intro x
    by_cases hx : x.val < v
    · rw [ite_eq_left (hx.trans_le h)]
      exact le_top
    · rw [ite_eq_right hx]
      exact bot_le
  · exact iInf_mono (fun a => strictNamedStationCut_mono (H a.val.1) a.val.2.targetVertex h)

theorem vertical_below_of_mark (F : Realization g) {g w : R} (h : g ≤ w)
    {a : Q} {d : V} (hm : condition a ≤ Mark F.height w d) :
    vertical F a g d ≤ w := by
  classical
  have hv (x : V) (hx : x ∈ w.graph.vertices) : x < d := by
    have hk := hm.trans (inf_le_left.trans (iInf_le _ (⟨x,hx⟩ : w.graph.vertices)))
    change condition a ≤ if x < d then ⊤ else ⊥ at hk
    by_contra hn
    rw [ite_eq_right hn] at hk
    exact roSet_bot a ((condition_le_iff _ _).1 hk)
  refine ⟨⟨fun x hx => ⟨h.1.1 hx,hv x hx⟩,fun x hx y hy => ?_⟩,fun u hu => ?_⟩
  · exact ⟨fun e => (graph_edge_iff h.1 hx hy).1 e.2.2,
      fun e => ⟨hv x hx,hv y hy,(graph_edge_iff h.1 hx hy).2 e⟩⟩
  · exact ⟨h.2 hu,hm.trans (inf_le_right.trans (iInf_le _ (⟨u,hu⟩ : w.entries)))⟩

variable (F : Realization g)

def Eligible (t : T) (xy : V × V) (p : g.Full) : Prop :=
  (∀ z ∈ p.val.2.entries, z.1 < t) ∧
    let r := read g (isLowerSet_Iio t) p
    condition r ≤ F.bit t xy.1 xy.2 ∨ condition r ≤ (F.bit t xy.1 xy.2)ᶜ

/-- The mask is an ordinal name determined by the raw syntax with
indices below t and the actual earlier guest bit. -/
def sourceMask (t : T) (xy : V × V) : Name B :=
  Bank.mask g.live (fun d => Mark F.height (cut t d)) (g.mixed_gate (Eligible F t xy))

/-- Membership of the actual ordinal and earlier antichain masks in
the owner's chosen elementary hulls. No decision or density is postulated. -/
def Captures : Prop :=
  ∀ t, (∀ e, mem (check (ordPreset (succ ν).ord)) (F.chain t e).hull = ⊤) ∧
    ∀ e x y, ordinalTrace L (F.chain t e).hull x ⊓ ordinalTrace L (F.chain t e).hull y ≤
      mem (sourceMask F t (x,y)) (F.chain t e).hull

/-- The public family mechanism can include precisely these parameters in
a newly constructed chain. This does not identify a prior arbitrary chain. -/
theorem source_parameter_chain (hν : ν.IsRegular)
    (hGCH : ∀ k, ℵ₀ ≤ k → k < ν → (2 : Cardinal) ^ k = succ k)
    (t : T) (base : V) :
    ∃ H : Name B, ∃ M : V → ActualStation H,
      NamedTransitive H ∧
      (∀ e, mem (check (ordPreset (succ ν).ord)) (M e).hull = ⊤) ∧
      (∀ e x y, ordinalTrace L (M e).hull x ⊓ ordinalTrace L (M e).hull y ≤
        mem (sourceMask F t (x,y)) (M e).hull) ∧
      ∃ (I : Type u) (params : I → Name B), ∀ j : V,
        ActualStationExtension H params t j (fun k => M k.val) (M j) :=
  actual_full_stations_with_source_pair_family hν hGCH (sourceMask F t) t base

theorem height_cofinal (hν : ν.IsRegular) (t : T) (x : V) :
    (⨆ z, namedCrossingHeight (F.height t) x z) = ⊤ := by
  obtain ⟨_,_,h⟩ := F.actual t
  exact printedHeightTest_cofinal hν (F.chain t) h x

end MixedSupport.Gate
