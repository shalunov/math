import IU1635Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

local notation "V" => Stage (succ ν)
local notation "I" => Stage ν
local notation "P" => Prep θ ν
local notation "U" => TopRows (Stage θ) ν

theorem ladder_fusion (h : Hyp (succ ν) θ ν) (C : NamedClub P V) (p : P) (b : V) :
    ∃ q ≤ p, ∃ s : ladderSet (succ ν) ν, ∀ i, b < s.val i ∧ C.pos (s.val i) q := by
  classical
  have hr := isRegular_succ h.reg.aleph0_le
  have hc := row_closedBelow (A := Stage θ) (B := V) hr
  have hI : #I < succ ν := (mk_ord_toType ν).trans_lt (lt_succ ν)
  let Good (i : I) (past : ∀ j : I, j < i → U × V) (w : U × V) : Prop :=
    ∃ ht : w.1 ≤ p.val.1, b < w.2 ∧ IsSuccLimit w.2 ∧ C.pos w.2 (putTop p w.1 ht) ∧
      ∀ j (hj : j < i), w.1 ≤ (past j hj).1 ∧ (past j hj).2 < w.2
  let step (i : I) (past : ∀ j, j < i → U × V) :=
    if e : ∃ w, Good i past w then e.choose else (p.val.1,b)
  let f : I → U × V := wellFounded_lt.fix step
  have hf (i : I) : Good i (fun j _ => f j) (f i) := by
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      suffices he : ∃ w, Good i (fun j _ => f j) w by
        rw [show f i = step i (fun j _ => f j) from WellFounded.fix_eq _ _ _]
        dsimp only [step]
        rw [dite_eq_left he]
        exact he.choose_spec
      let t (j : Iio i) := (f j.val).1
      have ht : Antitone t := by
        intro j k hj
        rcases hj.lt_or_eq with hj | hj
        · exact ((ih k.val k.property).choose_spec.2.2.2 j.val hj).1
        · exact hj ▸ le_rfl
      have hs := (DeltaCount.stage_initial_small i).trans (lt_succ ν)
      obtain ⟨u,hu,hu'⟩ := lowerBound_below_wellOrder hc hs t ht
        (base := p.val.1) (fun j => (ih j.val j.property).choose)
      let l (j : Iio i) := (f j.val).2
      obtain ⟨a,ha⟩ : BddAbove (range l) :=
        BddAbove.of_not_isCofinal fun hh =>
          ((Cardinal.mk_range_le.trans_lt hs).trans_eq (DeltaCount.stage_cof hr).symm).not_ge (cof_le hh)
      obtain ⟨z,v,hv,hz,he,_,hw⟩ := coherent_window_limit h.reg h.sm C (putTop p u hu) (max a b)
      have hl : IsSuccLimit z := DeltaCount.limit_of_large_cof_Iio
        (by rw [he]; exact one_lt_aleph0.trans_le h.reg.aleph0_le)
      refine ⟨(v,z),hv.trans hu,(le_max_right _ _).trans_lt hz,hl,?_,?_⟩
      · apply C.limit _ z hl
        intro y hy r hrr
        obtain ⟨c,hc',hw'⟩ := hw y hy
        obtain ⟨s,hss,x,hx,hxc,hC⟩ := hw' r hrr
        exact ⟨s,hss,x,hx,hxc.trans_lt hc',hC⟩
      · exact fun j hj => ⟨hv.trans (hu' ⟨j,hj⟩),
          (ha (mem_range_self ⟨j,hj⟩)).trans_lt ((le_max_left _ _).trans_lt hz)⟩
  have ha : Antitone (fun i => (f i).1) := by
    intro i j hij
    exact hij.lt_or_eq.elim (fun e => ((hf j).choose_spec.2.2.2 i e).1) (fun e => e ▸ le_rfl)
  obtain ⟨q,hq,hq'⟩ := lowerBound_below_wellOrder hc hI _ ha (base := p.val.1)
    (fun i => (hf i).choose)
  exact ⟨putTop p q hq,putTop_le _ _ _,⟨fun i => (f i).2,
    fun i j hij => ((hf j).choose_spec.2.2.2 i hij).2,fun i => (hf i).choose_spec.2.1⟩,
    fun i => ⟨(hf i).choose_spec.1,C.down _ (putTop_mono p hq (hf i).choose (hq' i))
      (hf i).choose_spec.2.2.1⟩⟩

theorem prep_guesses (h : Hyp Λ θ ν) :
    Guesses (Q Λ θ ν) Λ ν (ladderSet Λ ν) := by
  obtain rfl := h.next
  let : NoMaxOrder V := Cardinal.noMaxOrder h.omega
  let F : V → PosetRO P := fun _ => ⊤
  let C := namedClub_from_value _ (pasteClub_isClub F)
  let d : I := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.2 (aleph0_pos.trans_le h.reg.aleph0_le)⟩
  let p : P := ⟨(LockedRows.empty (aleph0_pos.trans_le h.omega),
    LockedRows.empty (aleph0_pos.trans_le h.reg.aleph0_le)),fun _ => empty_subset _⟩
  refine ⟨le_antisymm ?_ ?_,Subset.rfl,?_⟩
  · refine (mk_set_le _).trans ?_
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType,mk_ord_toType,
      ← h.gch ν h.reg.aleph0_le, ← power_mul, mul_eq_max h.reg.aleph0_le h.reg.aleph0_le,max_self]
  · let e (s : ladderSet (succ ν) ν) := s.val d
    have he : IsCofinal (range e) := by
      intro b
      obtain ⟨_,_,s,hs⟩ := ladder_fusion h C p b
      exact ⟨e s,mem_range_self _,(hs d).1.le⟩
    exact (DeltaCount.stage_cof (isRegular_succ h.reg.aleph0_le)).symm.trans_le
      ((cof_le he).trans Cardinal.mk_range_le)
  · intro W f
    let D := namedClub_from_value _ (pasteClub_isClub f)
    intro r hr
    apply (roSet_iSup _ _).2
    intro t ht
    obtain ⟨q,hq,s,hs⟩ := ladder_fusion h D t (Classical.choice (stage_nonempty_of_regular
      (isRegular_succ h.reg.aleph0_le)))
    refine ⟨q,hq,s,(roSet_iInf _ _).2 fun i => ?_⟩
    have hqC : q ∈ roSet (clubValue f) := (clubValue f).val.lower (hq.trans ht) hr
    have hp := (roSet_inf _ _ _).2 ⟨hqC,
      show q ∈ roSet (pasteClub (clubValue f) f (s.val i)) from (hs i).2⟩
    erw [pasteClub_context (clubValue f) f (s.val i)] at hp
    exact ((roSet_inf _ _ _).1 hp).2

end IU1635
