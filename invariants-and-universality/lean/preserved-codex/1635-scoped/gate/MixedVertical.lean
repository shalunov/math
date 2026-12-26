import MixedSupportGateOrigin

/-! Vertical cuts. The order of the signed tests matters. At a successor
we use the actual legal initial segment obtained by transfinite induction.
A source condition can be taken before a given cut if it can be taken
there densely in the preparation.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "P" => Prep θ ν
local notation "Atom" => ExactAtom V
variable {F : Realization g} {a b : Prep θ ν} {r s : Data θ ν}

def accepted (g : Gates θ ν) (a : P) (r : Data θ ν) (t : T) : Prop :=
  ∀ x, (t,x) ∈ r.entries →
    (a,cut t r) ∈ g.one t x ∧ ∀ y, (t,y) ∈ r.entries → (a,cut t r) ∈ g.two t x y

theorem legal_by_prefix (step : ∀ (t : T) (p : g.Before t),
    p.val = (a,cut t r) → accepted g a r t) : g.Legal a r := by
  change ∀ t, accepted g a r t
  intro t
  induction t using (wellFounded_lt (α := T)).induction with
  | h t ih =>
    have hl : g.Legal a (cut t r) := by
      intro j x hx
      have h := ih j hx.2 x hx.1
      rw [show cut j (cut t r) = cut j r from cut_keep (isLowerSet_Iio t) hx.2 r]
      exact ⟨h.1,fun y hy => h.2 y hy.1⟩
    exact step t ⟨(a,cut t r),fun _ h => h.2,hl⟩ rfl

theorem vertical_lt {t : T} {u : Atom} {d : V}
    (e : (t,u) ∈ (vertical F a r d).entries) : u.targetVertex < d := by
  obtain ⟨_,_,z,_⟩ := condition_choose e.2
  exact z.property.1.trans z.property.2

theorem vertical_of_dense {d : V} (hD : ∀ c ≤ a, ∃ e ≤ c, vertical F e r d ≤ s) :
    vertical F a r d ≤ s := by
  obtain ⟨c,_,hc⟩ := hD a le_rfl
  refine ⟨hc.1,?_⟩
  intro u hu
  refine ⟨(hc.2 hu).1,?_⟩
  apply (condition_le_iff _ _).2
  apply (regularize_roSet _ _).1
  intro b hb
  obtain ⟨c,hc,hl⟩ := hD b hb
  exact ⟨c,hc,(condition_le_iff _ _).1 (hl.2 hu).2⟩

theorem vertical_larger {d e : V} (h : d ≤ e) : vertical F b r e ≤ vertical F b r d :=
  ⟨firstGraphRestrict_nested _ h,fun _ hu => ⟨hu.1,hu.2.trans
    (strictNamedStationCut_mono _ _ h)⟩⟩

theorem vertical_before (t : T) (F : Realization g) (b : P) (r : Data θ ν) (d : V) :
    cut t (vertical F b r d) ≤ vertical F b (cut t r) d :=
  ⟨le_rfl,fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- A deciding witness for a source pair survives when both target atoms
are retained. The stage used in this proof may lie strictly between the
targets and the requested cutoff. -/
theorem keeps_decision {t : T} {x y z w d : V}
    (ha : b ≤ a) (hx : (t,.image x z) ∈ (vertical F b r d).entries)
    (hy : (t,.image y w) ∈ (vertical F b r d).entries)
    (hxz : x < z) (hyw : y < w)
    (hc : ∀ e v (c : P), c ≤ a → condition c ≤ F.height t e v → x < v → y < v →
      vertical F c (cut t r) v ≤ s) : cut t (vertical F b r d) ≤ s := by
  have hr : condition b ≤ strictNamedStationCut (F.height t) (max z w) d := by
    rcases le_total z w with he|he
    · rw [max_eq_right he]
      exact hy.2
    · rw [max_eq_left he]
      exact hx.2
  apply (vertical_before t F b r d).trans
  apply vertical_of_dense
  intro c hcb
  obtain ⟨u,hu,i,hi⟩ := condition_choose ((condition_mono hcb).trans hr)
  obtain ⟨v,hv,e,he⟩ := condition_choose hi
  have hx' := hxz.trans_le (le_max_left z w)
  have hy' := hyw.trans_le (le_max_right z w)
  exact ⟨v,hv.trans hu,(vertical_larger i.property.2.le).trans
    (hc e i.val v ((hv.trans hu).trans (hcb.trans ha)) he
      (hx'.trans i.property.1) (hy'.trans i.property.1))⟩

#print axioms legal_by_prefix
#print axioms keeps_decision
end MixedSupport.Gate
