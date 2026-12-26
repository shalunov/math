import IU1635Tables
import IU1635Ladders
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

variable {P C : Type u} [Preorder P] [Preorder C]
local notation "V" => Stage (succ ν)
local notation "I" => Stage ν
local notation "T" => Stage θ
local notation "U" => TopRows T ν
local notation "L" => Row T V ν
local notation "B" => PosetRO P
namespace Joint
variable (e : P ≃o C × Prep θ ν)


include e in
theorem power_lower (h : Hyp (succ ν) θ ν) (cc : CC P (succ ν))
    (μ : Cardinal.{u}) (hm : μ < θ) (H : Stage μ → I → B) :
    ∃ g : I → B, ∀ i, sameBits P g (H i) = ⊥ := by
  classical
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp
    (((mk_ord_toType ν).trans_le h.nu.le).trans_eq (mk_ord_toType _).symm)
  obtain ⟨K,hk,hH⟩ := host_support h cc (rows e) (fun p => (low e p).dom_small)
    hm ((mk_ord_toType ν).trans_le h.nu.le) H
  let W (a : T) (y : I) := word e a (b y)
  let D (a : T) := ⨅ i, (sameBits P (W a) (H i))ᶜ
  have full : (⨆ a, D a) = ⊤ := by
    apply eq_top_of_all_roSet
    intro r
    apply (roSet_iSup _ _).mpr
    intro p _
    obtain ⟨a,ha⟩ := fresh (((mk_union_le K (top e p).dom).trans_lt
      (add_lt_of_lt h.big hk ((top e p).dom_small.trans h.large))).trans_eq (mk_ord_toType θ).symm)
    obtain ⟨q,hq,hb⟩ := fresh_top e h p (a := a) (fun hx => ha (Or.inr hx)) (range b)
      (Cardinal.mk_range_le.trans_lt ((mk_ord_toType ν).trans_lt h.nu))
    refine ⟨q,hq,a,(roSet_iInf _ _).mpr fun i => (lower_mem_hnot _ _).mpr ?_⟩
    intro s hs he
    obtain ⟨y,hy⟩ := fresh_probe e h s b
    have he' := (condition_le_iff _ _).mpr ((roSet_iInf _ _).mp he y)
    exact disagree e h hk (a := a) (fun hz => ha (Or.inl hz))
      (value_mono (e.monotone hs).2.1 _ (hb (mem_range_self y))) hy
      (fun u _ => hH i y u) he'
  let : Nonempty T := ⟨Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (aleph0_pos.trans_le h.big)⟩⟩
  obtain ⟨d,hd⟩ := IU1632.Index.select D full.ge
  let g (y : I) := ⨆ a, d.piece a ⊓ W a y
  have mix (a : T) (y : I) : d.piece a ⊓ g y = d.piece a ⊓ W a y := by
    apply le_antisymm
    · unfold g
      rw [inf_iSup_eq]
      refine iSup_le fun z => ?_
      by_cases ha : a = z
      · subst z
        exact inf_le_right
      exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
        (d.apart ha).le_bot).trans bot_le
    · exact le_inf inf_le_left (le_iSup_of_le a le_rfl)
  refine ⟨g,fun i => bot_unique ?_⟩
  rw [← top_inf_eq (sameBits P g (H i)),← d.total,iSup_inf_eq]
  apply iSup_le
  intro a
  have hneg : d.piece a ≤ (sameBits P (W a) (H i))ᶜ :=
    (show d.piece a ≤ D a from (top_inf_eq _).symm.trans_le (hd a)).trans (iInf_le _ i)
  refine (le_inf ?_ (inf_le_left.trans hneg)).trans_eq inf_compl_eq_bot
  refine le_iInf fun y => (ShelahActual.equivBool_context ..).mpr ?_
  have hy := (ShelahActual.equivBool_context ..).mp
    (show sameBits P g (H i) ≤ biimp (g y) (H i y) from iInf_le _ y)
  rw [inf_right_comm,← mix a y,inf_right_comm,inf_assoc,hy,← inf_assoc]

include e in
theorem powers (h : Hyp (succ ν) θ ν) (hs : #P ≤ θ) (cc : CC P (succ ν)) :
    Powers P (succ ν) θ ν := by
  refine ⟨⟨power_upper h hs cc h.nu.le,power_lower e h cc⟩,
    power_upper h hs cc le_rfl,?_⟩
  intro μ hm H
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp
    (((mk_ord_toType ν).trans_le h.nu.le).trans_eq (mk_ord_toType _).symm)
  obtain ⟨g,hg⟩ := power_lower e h cc μ hm (fun i y => H i (b y))
  let : Nonempty I := stage_nonempty_of_regular h.reg
  refine ⟨fun x => g (Function.invFun b x),fun i => bot_unique (le_trans ?_ (hg i).le)⟩
  apply le_iInf
  intro y
  exact iInf_le_of_le (b y) (by simp only [Function.leftInverse_invFun b.injective y,le_refl])

end Joint

theorem prep_powers (h : Hyp Λ θ ν) : Powers (Q Λ θ ν) Λ θ ν := by
  obtain rfl := h.next
  exact Joint.powers (trivialFactor θ ν) h (prep_size h).le (prep_cc h)

theorem reals_powers (h : Hyp Λ θ ν) : Powers (WithReals Λ θ ν) Λ θ ν := by
  obtain rfl := h.next
  exact Joint.powers (OrderIso.refl _) h (reals_size h) (reals_cc h)

theorem preparation (h : Hyp Λ θ ν) : Preparation Λ θ ν :=
  ⟨prep_size h,prep_closed h,prep_cc h,prep_preserves h,prep_powers h,prep_guesses h⟩

theorem negative (h : Hyp Λ θ ν) : Negative Λ θ ν :=
  ⟨prep_tables h,reals_tables h,reals_powers h⟩

end IU1635
