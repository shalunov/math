import IU1635Comparison
/-! Pull a named subclub back to the preparation. A small bank of
possibilities for the first hit supplies an upper bound while keeping
the lower row condition fixed. Fuse countably many such windows. -/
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

local notation "U" => TopRows T ν

def allOver (X : PosetRO g.Full) (p : P) := ∀ r : g.Full, r.val.1 ≤ p → r ∈ roSet X

theorem allOver_regular (X : PosetRO g.Full) (p : P) :
    regularize (allOver (g := g) X) p ↔ allOver X p := by
  constructor
  · intro h w hw
    apply (regularize_roSet _ _).mp
    intro r hr
    obtain ⟨q,hq,hx⟩ := h r.val.1 (hr.1.trans hw)
    obtain ⟨s,hs,he⟩ := reduce_prep r hq
    exact ⟨s,hs,hx s he.le⟩
  · exact fun h q hq => ⟨q,le_rfl, fun r hr => h r (hr.trans hq)⟩

theorem window (h : Hyp (succ ν) θ ν) (cc : g.CC)
    (F : V → PosetRO g.Full) (hf : clubValue F = ⊤) (b : V) (p : P) :
    ∃ t : U, ∃ ht : t ≤ p.val.1, ∃ c > b,
      ∀ w : g.Full, w.val.1 ≤ putTop p t ht →
        ∃ s ≤ w, ∃ x > b, x ≤ c ∧ s ∈ roSet (F x) := by
  classical
  let E (x : V) := if b < x then F x else ⊥
  have he : (⨆ x, leastRead E x) = ⊤ := by
    rw [leastRead_cover]
    refine top_unique (hf.ge.trans (inf_le_left.trans ((iInf_le _ b).trans ?_)))
    refine iSup_le fun z => le_iSup_of_le z.val ?_
    exact (ite_eq_left (mem_Ioi.mp z.property)).ge
  let R (c : V) (q : P) := ∀ w : g.Full, w.val.1 ≤ q →
    ∃ s ≤ w, ∃ x > b, x ≤ c ∧ s ∈ roSet (F x)
  have hl (c : V) : IsLowerSet {q | R c q} :=
    fun _ _ hq hr w hw => hr w (hw.trans hq)
  let N (c : V) := regularOpenOfLower _ (hl c)
  have hn : condition p ≤ ⨆ c, N c := by
    rw [condition_le_iff,roSet_iSup]
    intro q _
    obtain ⟨r,hr,c,hc⟩ := bounds (coherent_preparation_middle_protection h.reg h.sm)
      (fun i => lt_succ_iff.mp (DeltaCount.stage_initial_small i)) (Function.Embedding.refl _)
      cc (leastRead E) (fun _ _ => leastRead_disjoint E) q b
    refine ⟨r,hr,c,(mem_regularOpenOfLower _ _ _).mpr fun t ht => ⟨t,le_rfl,?_⟩⟩
    intro w hw
    obtain ⟨s,hs,x,hx⟩ := condition_choose (show condition w ≤ ⨆ x, leastRead E x by rw [he]; exact le_top)
    have he' : condition s ≤ E x := hx.trans inf_le_left
    have hbx : b < x := by
      by_contra hn'
      exact no_bottom s (he'.trans_eq (ite_eq_right hn'))
    exact ⟨s,hs,x,hbx,le_of_not_gt (fun hxc => hc x hxc s (hs.1.trans (hw.trans ht)) hx),
      (condition_le_iff _ _).mp (he'.trans_eq (ite_eq_left hbx))⟩
  obtain ⟨t,ht,S,hS,hd⟩ := coherent_small_decision_bank h.reg h.sm p N hn
  obtain ⟨c,hc⟩ : BddAbove S := BddAbove.of_not_isCofinal fun hh =>
    (hS.trans_eq (DeltaCount.stage_cof (isRegular_succ h.reg.aleph0_le)).symm).not_ge (cof_le hh)
  let : NoMaxOrder V := Cardinal.noMaxOrder h.omega
  obtain ⟨a,ha⟩ := exists_gt (max b c)
  refine ⟨t,ht,a,(le_max_left _ _).trans_lt ha,?_⟩
  intro w hw
  obtain ⟨s,hs,y,hy,hn'⟩ := hd w.val.1 hw
  obtain ⟨r,hr,hR⟩ := (mem_regularOpenOfLower _ (hl y) s).mp ((condition_le_iff _ _).mp hn') s le_rfl
  obtain ⟨v,hv,he'⟩ := reduce_prep w (hr.trans hs)
  obtain ⟨u,hu,x,hx,hxy,hux⟩ := hR v he'.le
  exact ⟨u,hu.trans hv,x,hx,hxy.trans ((hc hy).trans ((le_max_right _ _).trans ha.le)),hux⟩

theorem subclub (h : Hyp (succ ν) θ ν) (cc : g.CC)
    (F : V → PosetRO g.Full) (hf : clubValue F = ⊤) :
    ∃ C : NamedClub P V, ∀ z p, C.pos z p → allOver (F z) p := by
  let hr := isRegular_succ h.reg.aleph0_le
  refine ⟨⟨fun z => allOver (F z), fun z => allOver_regular _,?_,?_⟩, fun _ _ hh => hh⟩
  · intro b p
    let D (x y : Iic p.val.1 × V) := ∀ w : g.Full,
      w.val.1 ≤ putTop p y.1.val y.1.property →
      ∃ s ≤ w, ∃ z > x.2, z ≤ y.2 ∧ s ∈ roSet (F z)
    have hd (x : Iic p.val.1 × V) : ∃ y, y.1 ≤ x.1 ∧ x.2 < y.2 ∧ D x y := by
      obtain ⟨t,ht,c,hc,hd⟩ := window h cc F hf x.2 (putTop p x.1.val x.1.property)
      exact ⟨(⟨t,ht.trans x.1.property⟩,c),ht,hc,hd⟩
    have ho := h.reg.aleph0_le.trans_lt h.nu
    obtain ⟨t,_,z,hz,hz',seq,hs,hc⟩ := actual_omega_cut_fusion ho
      (ho.trans_eq (DeltaCount.stage_cof hr).symm)
      (ShelahDensity.below_closed (row_closedBelow hr) p.val.1) D hd
      ⟨p.val.1,show p.val.1 ≤ p.val.1 from le_rfl⟩ b
    refine ⟨putTop p t.val t.property,putTop_le _ _ _,z,hz,?_⟩
    intro w hw
    apply (namedClub_from_value F hf).limit w z hz'
    intro a ha v hv
    obtain ⟨n,hn⟩ := hc a ha
    obtain ⟨s,hsv,x,hx,hx',hsx⟩ := (hs n).2.2 v
      (hv.1.trans (hw.trans (putTop_mono p _ _ (hs (n+1)).1)))
    exact ⟨s,hsv,x,(hn n le_rfl).trans hx,hx'.trans_lt (hs (n+1)).2.1,hsx⟩
  · intro p z hz hm w hw
    apply (namedClub_from_value F hf).limit w z hz
    intro a ha v hv
    obtain ⟨q,hq,b,hb,hb',hq'⟩ := hm a ha v.val.1 (hv.1.trans hw)
    obtain ⟨s,hs,he⟩ := reduce_prep v hq
    exact ⟨s,hs,b,hb,hb',hq' s he.le⟩

theorem guesses (h : Hyp (succ ν) θ ν) (cc : g.CC) :
    Guesses g.Full (succ ν) ν (ladderSet (succ ν) ν) := by
  refine ⟨(prep_guesses h).1,Subset.rfl,?_⟩
  intro W f
  let : NoMaxOrder V := Cardinal.noMaxOrder h.omega
  obtain ⟨D,hD⟩ := subclub h cc _ (pasteClub_isClub f)
  intro r hr
  apply (roSet_iSup _ _).2
  intro t ht
  obtain ⟨q,hq,s,hs⟩ := ladder_fusion h D t.val.1 (Classical.choice (stage_nonempty_of_regular
    (isRegular_succ h.reg.aleph0_le)))
  obtain ⟨w,hw,he⟩ := reduce_prep t hq
  refine ⟨w,hw,s,(roSet_iInf _ _).2 fun i => ?_⟩
  have hwC : w ∈ roSet (clubValue f) := (clubValue f).val.lower (hw.trans ht) hr
  have hp := (roSet_inf _ _ _).2 ⟨hwC,hD _ _ (hs i).2 w he.le⟩
  erw [pasteClub_context (clubValue f) f (s.val i)] at hp
  exact ((roSet_inf _ _ _).1 hp).2

end Gates
end IU1635
