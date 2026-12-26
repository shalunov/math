import IU862NativeCreditFirstStrategy

/-! Rounded lower bounds for the attainable rational credits of a fixed
response. The empty offer bank has its genuine cylinder capacity as
floor; no positive but unattainable offer is introduced. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6600000
set_option maxRecDepth 7000

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

variable {Γ : Type u} {C : Ctx M Γ}

def FloorProp (M : Model.{u}) (cap O z : M.obj) :=
  M.mem z (PositiveQ M) ∧ ∃ t, M.mem t (PositiveQ M) ∧ M.mem t cap ∧
    QLt (qRead M z) (qRead M t) ∧
    ∀ k, M.mem k O → QLt (qRead M t) (qRead M k)

def OfferFloor (M : Model.{u}) (cap O : M.obj) := collect M (FloorProp M cap O)

theorem dFloorProp {cap O z : Γ → M.obj} (dc : V C cap) (do' : V C O) (dz : V C z) :
    D C (fun a => FloorProp M (cap a) (O a) (z a)) := by
  unfold FloorProp
  apply D.and (dz.mem (V.const _))
  apply D.ex
  let t := V.last C
  apply D.and (t.mem (V.const _))
  apply D.and (t.mem dc.up)
  apply D.and (dObjQLt dz.up t)
  apply D.all
  exact ((V.last C.up).mem do'.up.up).imp (dObjQLt t.up (V.last C.up))

theorem offerFloor_spec (cap O z : M.obj) :
    M.mem z (OfferFloor M cap O) ↔ FloorProp M cap O z := by
  apply collect_spec
  obtain ⟨G,h⟩ := sep (PositiveQ M) (dFloorProp (V.const cap) (V.const O) (V.root M))
  exact ⟨G,fun z => (h z).trans ⟨And.right,fun a => ⟨a.1,a⟩⟩⟩

theorem offerFloor_pos {cap O : M.obj} {q : QPos M} :
    cutHas (OfferFloor M cap O) q ↔ ∃ t : QPos M, cutHas cap t ∧ QLt q t ∧
      ∀ z, M.mem z O → QLt t (qRead M z) := by
  rw [cutHas,offerFloor_spec,FloorProp,qRead_code]
  constructor
  · rintro ⟨_,t,p,c,b,h⟩
    exact ⟨qRead M t,by rwa [cutHas,qCode_read p],b,h⟩
  · rintro ⟨t,c,b,h⟩
    exact ⟨qCode_mem q,_,qCode_mem t,c,by rwa [qRead_code],by rwa [qRead_code]⟩

theorem offerFloor_mem (cap O : M.obj) : M.mem (OfferFloor M cap O) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨fun z h => ((offerFloor_spec _ _ _).mp h).1,?_,?_⟩
  · intro a b pa cb e
    have bb := (offerFloor_spec _ _ _).mp cb
    rcases bb.2 with ⟨u,pu,c,h,r⟩
    exact (offerFloor_spec _ _ _).mpr ⟨pa,u,pu,c,qLt_trans ((fractionOrder_cmp_read pa bb.1).mp e) h,r⟩
  · intro z h
    obtain ⟨p,y,py,c,d,e⟩ := (offerFloor_spec _ _ _).mp h
    obtain ⟨q,zq,qy⟩ := q_dense d
    exact ⟨qCode q,(offerFloor_spec _ _ _).mpr ⟨qCode_mem q,y,py,c,by rwa [qRead_code],e⟩,
      (fractionOrder_cmp_read p (qCode_mem q)).mpr (by rwa [qRead_code])⟩

theorem offerFloor_below_capacity {cap O : M.obj} (hc : M.mem cap (NumberCuts M)) :
    M.sub (OfferFloor M cap O) cap := by
  intro z h
  have a := (offerFloor_spec _ _ _).mp h
  obtain ⟨t,p,b,e,_⟩ := a.2
  rw [← qCode_read a.1]
  exact numerical_cut_down hc (by rwa [cutHas,qCode_read p]) e

theorem offerFloor_strict {cap O : M.obj} {q : QPos M} (h : cutHas (OfferFloor M cap O) q)
    {z : M.obj} (e : M.mem z O) : QLt q (qRead M z) := by
  obtain ⟨t,_,l,p⟩ := offerFloor_pos.mp h
  exact qLt_trans l (p _ e)

theorem offer_near_floor {cap O : M.obj} {u t : QPos M}
    (hu : ¬ cutHas (OfferFloor M cap O) u) (ut : QLt u t) (tc : cutHas cap t) :
    ∃ z, M.mem z O ∧ ¬ QLt t (qRead M z) := by
  apply Classical.byContradiction
  intro no
  exact hu (offerFloor_pos.mpr ⟨t,tc,ut,fun z e =>
    Classical.byContradiction (fun p => no ⟨z,e,p⟩)⟩)

theorem upper_rational_near_cut {L : M.obj} (l : M.mem L (NumberCuts M))
    (bounded : M.sub L (CutOne M)) (ε : QPos M) :
    ∃ u : QPos M, ¬ cutHas L u ∧ cutHas (CutAdd M L (RationalCut M ε)) u := by
  have h := cut_not_absorb_positive l bounded ε
  obtain ⟨z,hz⟩ := not_forall.mp h
  have p : M.mem z (CutAdd M L (RationalCut M ε)) :=
    Classical.byContradiction (fun e => hz (fun d => (e d).elim))
  have n : ¬ M.mem z L := fun e => hz (fun _ => e)
  have hp := ((numerical_cut_spec _).mp (cutAdd_mem l (rationalCut_mem ε))).1 _ p
  exact ⟨qRead M z,by rwa [cutHas,qCode_read hp],by rwa [cutHas,qCode_read hp]⟩

theorem qLt_left_of_not_lt {a b c : QPos M} (n : ¬ QLt b a) (h : QLt b c) : QLt a c := by
  rcases q_trichotomy a b with p|e|q
  · exact qLt_trans p h
  · exact (qEq_lt_left e).mpr h
  · exact (n q).elim

theorem q_add_congr_right (a : QPos M) {b c : QPos M} (h : QEq b c) :
    QEq (qAdd a b) (qAdd a c) := by
  change (a.num *ₘ b.den +ₘ b.num *ₘ a.den) *ₘ (a.den *ₘ c.den) =
    (a.num *ₘ c.den +ₘ c.num *ₘ a.den) *ₘ (a.den *ₘ b.den)
  rw [add_mul,add_mul]
  have ab : (a.num *ₘ b.den) *ₘ (a.den *ₘ c.den) =
      (a.num *ₘ c.den) *ₘ (a.den *ₘ b.den) := by simp only [mul_left_comm,mul_comm]
  have cd : (b.num *ₘ a.den) *ₘ (a.den *ₘ c.den) =
      (c.num *ₘ a.den) *ₘ (a.den *ₘ b.den) := by
    calc
      _ = (b.num *ₘ c.den) *ₘ (a.den *ₘ a.den) := by simp only [mul_left_comm,mul_comm]
      _ = (c.num *ₘ b.den) *ₘ (a.den *ₘ a.den) := congrArg (fun x => x *ₘ (a.den *ₘ a.den)) h
      _ = _ := by simp only [mul_left_comm,mul_comm]
  rw [ab,cd]

theorem q_add_congr_left (a : QPos M) {b c : QPos M} (h : QEq b c) :
    QEq (qAdd b a) (qAdd c a) :=
  qEq_trans (q_add_comm b a) (qEq_trans (q_add_congr_right a h) (q_add_comm a c))

theorem q_add_rotate_four (a b c d : QPos M) :
    QEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) := by
  apply qEq_trans (q_add_assoc a b (qAdd c d))
  apply qEq_trans (q_add_congr_right a (qEq_symm (q_add_assoc b c d)))
  apply qEq_trans (q_add_congr_right a (q_add_congr_left d (q_add_comm b c)))
  apply qEq_trans (q_add_congr_right a (q_add_assoc c b d))
  exact qEq_symm (q_add_assoc a c (qAdd b d))

theorem q_half_pair (a : QPos M) : QEq (qAdd (qHalf a) (qHalf a)) a := by
  change (a.num *ₘ (a.den +ₘ a.den) +ₘ a.num *ₘ (a.den +ₘ a.den)) *ₘ a.den =
    a.num *ₘ ((a.den +ₘ a.den) *ₘ (a.den +ₘ a.den))
  simp only [mul_add,add_assoc,mul_left_comm,mul_comm]

theorem coupled_floor_cover {cap O P : M.obj}
    (capcut : M.mem cap (NumberCuts M)) (capone : M.sub cap (CutOne M))
    (no : ∀ z v, M.mem z O → M.mem v P → ¬ cutHas cap (qAdd (qRead M z) (qRead M v))) :
    M.sub cap (CutAdd M (OfferFloor M cap O) (OfferFloor M cap P)) := by
  let L := OfferFloor M cap O
  let R := OfferFloor M cap P
  have lm := offerFloor_mem cap O
  have rm := offerFloor_mem cap P
  intro z e
  let q := qRead M z
  have zz := qCode_read (((numerical_cut_spec _).mp capcut).1 _ e)
  change M.mem z (CutAdd M L R)
  rw [← zz]
  apply Classical.byContradiction
  intro outside
  obtain ⟨r,rc,qr⟩ := numerical_cut_round capcut (p:=q) (by rwa [cutHas,zz])
  obtain ⟨ε,qrε⟩ := choose_sum_slack qr
  let δ := qHalf ε
  have dd : QLt (qAdd q (qAdd δ δ)) r :=
    (qEq_lt_left (q_add_congr_right q (q_half_pair ε))).mpr qrε
  obtain ⟨u,un,ul⟩ := upper_rational_near_cut lm
    (fun x a => capone _ (offerFloor_below_capacity capcut x a)) δ
  obtain ⟨v,vn,vr⟩ := upper_rational_near_cut rm
    (fun x a => capone _ (offerFloor_below_capacity capcut x a)) δ
  have huv : QLt (qAdd u v) r := by
    apply Classical.byContradiction
    intro contra
    obtain ⟨s,down,up⟩ := q_dense dd
    have bound : QLt s (qAdd u v) := by
      rcases q_trichotomy (qAdd u v) r with h | e | h
      · exact (contra h).elim
      · exact (qEq_lt_right e).mpr up
      · exact qLt_trans up h
    have h := (cutAdd_has (cutAdd_mem lm (rationalCut_mem δ))
      (cutAdd_mem rm (rationalCut_mem δ)) s).mpr (.inr (.inr ⟨u,v,ul,vr,bound⟩))
    rw [← cut_add_assoc (cutAdd_mem lm (rationalCut_mem δ)) rm (rationalCut_mem δ),
      cut_add_rotate lm (rationalCut_mem δ) rm,
      cut_add_assoc (cutAdd_mem lm rm) (rationalCut_mem δ) (rationalCut_mem δ),cut_add_rational] at h
    exact cut_slack_not_above (cutAdd_mem lm rm) outside down h
  obtain ⟨ζ,ζa⟩ := choose_sum_slack huv
  let t := qAdd u (qHalf ζ)
  let w := qAdd v (qHalf ζ)
  have z0 : QLt u t := q_lt_add_left _ _
  have z1 : QLt v w := q_lt_add_left _ _
  have hs : QLt (qAdd t w) r := by
    have ee : QEq (qAdd t w) (qAdd (qAdd u v) ζ) := by
      unfold t w
      exact qEq_trans (q_add_rotate_four u (qHalf ζ) v (qHalf ζ))
        (q_add_congr_right (qAdd u v) (q_half_pair ζ))
    exact (qEq_lt_left ee).mpr ζa
  have tc := numerical_cut_down capcut rc (qLt_trans (q_lt_add_left t w) hs)
  have wc := numerical_cut_down capcut rc (qLt_trans (q_lt_add_right t w) hs)
  obtain ⟨i,io,ni⟩ := offer_near_floor un z0 tc
  obtain ⟨j,jp,nj⟩ := offer_near_floor vn z1 wc
  have hi := qLt_left_of_not_lt (fun h => ni ((q_add_lt_right w).mp h)) hs
  have hj := qLt_left_of_not_lt (fun h => nj ((q_add_lt_left (qRead M i)).mp h)) hi
  exact no i j io jp (numerical_cut_down capcut rc hj)

end IU862.Native.Arithmetic
end
