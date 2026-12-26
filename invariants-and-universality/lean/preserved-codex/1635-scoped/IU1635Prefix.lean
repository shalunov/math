import IU1635Script
/-! Restriction and amalgamation across a genuine initial segment. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem lower_data {d e : Data θ ν} {p : P} (hd : g.Legal p d)
    (he : e.graph ≤ d.graph) (hs : e.entries ⊆ d.entries)
    (hx : ∀ i a, (i,a) ∈ e.entries → (cut i d).entries ⊆ (cut i e).entries) :
    g.Legal p e := by
  intro i a ha
  have h : (p,cut i e) ≤ (p,cut i d) := ⟨le_rfl,he,hx i a ha⟩
  exact ⟨(g.one i a).lower h (hd i a (hs ha)).1,fun b hb =>
    (g.two i a b).lower h ((hd i a (hs ha)).2 b (hs hb))⟩

def prior (i : T) (p : g.Full) : g.Before i :=
  ⟨(p.val.1,cut i p.val.2),fun _ h => h.2,
    lower_data p.property.2 le_rfl (fun _ h => h.1) fun _ _ h _ hz =>
      ⟨⟨hz.1,hz.2.trans h.2⟩,hz.2⟩⟩

theorem prior_mono (i : T) {p q : g.Full} (h : q ≤ p) :
    prior i q ≤ prior i p := ⟨h.1,cut_mono i h.2⟩

theorem before_closed (g : Gates θ ν) (h : ν.IsRegular) (i : T) :
    SparseSpectrum.ClosedBelow ν (g.Before i) := by
  intro o ho f hf
  obtain ⟨p,hp⟩ := coherent_rows_closed_short h o ho (fun j => (f j).val.1)
    (fun _ _ h => (hf h).1)
  obtain ⟨d,hd,hl⟩ := chain_union (g := g) h ho (fun j => (f j).val.2)
    (fun _ _ h => (hf h).2)
  let r := insert p d (hl p (fun j => lower_prep (f j).property.2 (hp j)))
  exact ⟨prior i r,fun j => ⟨hp j,(hd j).1,fun _ hz =>
    ⟨(hd j).2 hz,(f j).property.1 _ hz⟩⟩⟩

theorem joinBefore (h : ν.IsRegular) (i : T) (p : g.Full) (r : g.Before i)
    (hr : r ≤ prior i p) : ∃ t ≤ p, prior i t = r ∧
      ∀ a, (i,a) ∈ t.val.2.entries ↔ (i,a) ∈ p.val.2.entries := by
  let d : Data θ ν := ⟨r.val.2.graph, r.val.2.entries ∪ p.val.2.entries,
    (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le r.val.2.small p.val.2.small)⟩
  have hp : d ≤ p.val.2 := ⟨hr.2.1,subset_union_right⟩
  have he : cut i d = r.val.2 := by
    have he' : (cut i d).entries = r.val.2.entries := by
      ext z
      exact ⟨fun hz => hz.1.elim id (fun a => hr.2.2 ⟨a,hz.2⟩),
        fun hz => ⟨Or.inl hz,r.property.1 _ hz⟩⟩
    exact congrArg (fun S : {S : Set (T × Atom) // #S < ν} =>
      Data.mk r.val.2.graph S.val S.property)
      (show (⟨(cut i d).entries,(cut i d).small⟩ : {S : Set (T × Atom) // #S < ν}) =
        ⟨r.val.2.entries,r.val.2.small⟩ from Subtype.ext he')
  have hl : g.Legal r.val.1 d := by
    intro j a ha
    by_cases hj : j < i
    · have hs : (r.val.1,cut j d) ≤ (r.val.1,cut j r.val.2) :=
        ⟨le_rfl,cut_mono j ⟨le_rfl,subset_union_left⟩⟩
      have hm (a) (hz : (j,a) ∈ d.entries) : (j,a) ∈ r.val.2.entries :=
        hz.elim id (fun z => hr.2.2 ⟨z,hj⟩)
      exact ⟨(g.one j a).lower hs (r.property.2 _ _ (hm _ ha)).1,fun b hb =>
        (g.two j a b).lower hs ((r.property.2 j _ (hm _ ha)).2 _ (hm _ hb))⟩
    · have hs : (r.val.1,cut j d) ≤ (p.val.1,cut j p.val.2) := ⟨hr.1,cut_mono j hp⟩
      have hm (a) (hz : (j,a) ∈ d.entries) : (j,a) ∈ p.val.2.entries :=
        hz.elim (fun z => (hj (r.property.1 _ z)).elim) id
      exact ⟨(g.one j a).lower hs (p.property.2 _ _ (hm _ ha)).1,fun b hb =>
        (g.two j a b).lower hs ((p.property.2 j _ (hm _ ha)).2 _ (hm _ hb))⟩
  exact ⟨insert _ _ hl,⟨hr.1,hp⟩,Subtype.ext (Prod.ext rfl he),fun a =>
    ⟨fun hz => hz.elim (fun z => (lt_irrefl i (r.property.1 _ z)).elim) id,Or.inr⟩⟩

namespace Script
variable (s : Script g)

theorem fresh_target (h : ν.IsRegular) (i : T) (x : V) (U : Set V) (hu : #U < ν)
    (p : P) : ∃ q ≤ p, ∃ y : V, x < y ∧ y ∉ U ∧
      condition q ≤ printedAllowedValue (s.M i) x (check (L y)) := by
  obtain ⟨I,params,hst⟩ := s.station i
  obtain ⟨r,hr,Y,hy,hne⟩ := printedFreshWindowFull h (s.M i) hst x hu
    (fun z => check (L z.val)) p
  have hc := hy.trans (inf_le_left.trans inf_le_right)
  rw [check_ordPreset] at hc
  simp only [mem,idx,weight,item,top_inf_eq] at hc
  obtain ⟨q,hq,y,he⟩ := condition_choose hc
  have ha := (le_inf he ((condition_mono hq).trans
    (hy.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))).trans
    (printedWindow_value_congr (s.M i) x Y (check (L y)))
  refine ⟨q,hq.trans hr,y,?_,?_,ha⟩
  · have hlt := ha.trans inf_le_left
    rw [check_ordLabel_mem_exact] at hlt
    exact lt_of_not_ge fun hge => no_bottom q (hlt.trans_eq (ite_eq_right (not_lt_of_ge hge)))
  · intro hmem
    exact no_bottom q ((le_inf he ((condition_mono hq).trans (hne ⟨y,hmem⟩))).trans_eq inf_compl_eq_bot)

include s in
theorem images {p : g.Full} {i : T} {x y z w : V}
    (hx : (i,.image x z) ∈ p.val.2.entries) (hy : (i,.image y w) ∈ p.val.2.entries) :
    (x = y ↔ z = w) ∧
      condition (prior i p) ⊓ s.bit i x y =
      condition (prior i p) ⊓ (g.head (Iio i)).edge z w :=
  (stageTwoTest_maps (g.head (Iio i)) (s.R i) (prior i p) x y z w).mp
    (((s.tests i (prior i p)).2 (.image x z) (.image y w)).mp ((p.property.2 _ _ hx).2 _ hy))

theorem allowed {p : g.Full} {i : T} {x z : V}
    (hx : (i,.image x z) ∈ p.val.2.entries) :
    x < z ∧ condition p.val.1 ≤ printedAllowedValue (s.M i) x (check (L z)) := by
  have he := ((s.tests i (prior i p)).1 (.image x z)).mp (p.property.2 _ _ hx).1
  by_cases h : x < z
  · rw [stageOneTest,ite_eq_left h] at he
    exact ⟨h,((g.head (Iio i)).prepPull_forces _ (prior i p)).mp he⟩
  · rw [stageOneTest,ite_eq_right h] at he
    exact (no_bottom _ he).elim

end Script
end Gates
end IU1635
