import IU311Pins
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-- The two directions of the section theorem used here. Both range over
first-order predicates only. The second permits different target slots
for the roles held in common. -/
def FromSlices (M : Model.{u}) (q a : M.obj) :=
  ∀ P, D (base M) P →
    (∀ p, ArrayOn M q p → Residual M q (fixSlots M a p) P) →
    Residual M q M.empty P

def ToSlices (M : Model.{u}) (q a b c d f : M.obj) :=
  ∀ p, ArrayOn M q p → ∀ P, D (base M) P →
    Residual M d (place M d c f p) P →
    Residual M q (fixSlots M a p) (fun r => Residual M d (place M d b f r) P)

def Decided (M : Model.{u}) (d u L : M.obj) :=
  ∀ w, M.mem w (Cantor M) → Available M d u L w ∨
    Residual M d u (fun x => ¬ M.mem w (read M L x))

/-- No selector occurs in any exceptional set. -/
def Side (M : Model.{u}) (a b c d f L e g R p : M.obj) :=
  ∀ w, M.mem w (Labels M d (place M d a f p) L) →
    M.mem w (Labels M e (place M e b g p) R) →
    M.mem w (Labels M e (place M e c g p) R)

def Cross (M : Model.{u}) (a b c d f L e g R p : M.obj) :=
  Side M a b c d f L e g R p ∧ Side M b a c e g R d f L p

syntax "s311" : tactic
macro_rules
  | `(tactic| s311) => `(tactic| first
    | with_reducible apply vLabels | with_reducible apply vPlace | with_reducible apply dAvailable
    | with_reducible apply dResidual | with_reducible apply dTests | with_reducible apply dPass
    | with_reducible apply vFix | with_reducible apply vBoards | sBoard)
macro "cross311" : tactic => `(tactic| repeat' s311)

variable {q a b c d f L e g R : M.obj}

theorem side_def (a b c d f L e g R : M.obj) :
    D (base M) (Side M a b c d f L e g R) := by unfold Side; cross311

def BadCross (M : Model.{u}) (q a b c d f L e g R : M.obj) :=
  cut M (Boards M q) (fun p => ¬ Cross M a b c d f L e g R p)

theorem bad_cross_iff (q a b c d f L e g R p : M.obj) :
    M.mem p (BadCross M q a b c d f L e g R) ↔
      ArrayOn M q p ∧ ¬ Cross M a b c d f L e g R p := by
  have hd := ((side_def (M:=M) a b c d f L e g R).and (side_def b a c e g R d f L)).neg
  unfold BadCross Cross
  rw [mem_cut _ hd,mem_boards]

/-- External dependencies concern the relative topologies and one
arbitrary relation. There is no assigned family of lifts. -/
structure PinRules (M : Model.{u}) (q a d f L : M.obj) : Prop where
  loc : Locations M q a d f
  list : BoardList M d L
  regular : ∀ p, ArrayOn M q p → CategoryRules M d (place M d a f p)
  select : ∀ p, ArrayOn M q p → LocalSelection M d (place M d a f p)
  intersect : ∀ p, ArrayOn M q p → OmegaMeet M q (fixSlots M a p)
  from_slices : FromSlices M q a

theorem private_side (hl : PinRules M q a d f L) (hr : PinRules M q b e g R)
    (hca : M.sub c a) (ku : ToSlices M q a b c e g)
    (dec : ∀ p, ArrayOn M q p → Decided M e (place M e c g p) R) :
    Residual M q M.empty (Side M a b c d f L e g R) := by
  apply hl.from_slices _ (side_def _ _ _ _ _ _ _ _ _)
  intro p hp
  let U := Labels M d (place M d a f p) L
  obtain ⟨t,_,ht⟩ := labels_countable (hl.regular _ hp) (marked_place hl.loc hp)
    hl.list (hl.select _ hp)
  let check (i r : M.obj) := M.mem (read M t i) U →
    M.mem (read M t i) (Labels M e (place M e b g r) R) →
    M.mem (read M t i) (Labels M e (place M e c g p) R)
  have hk : D (base M).up (fun x => check x.1 x.2) := by unfold check; cross311
  have step (i : N M) : Residual M q (fixSlots M a p) (check i.v) := by
    let w := read M t i.v
    have trivial_res : Residual M q (fixSlots M a p) (fun _ => True) := by
      have htx : Tests M q (fixSlots M a p)
          (tab M M.omega (fun _ => Boards M q)) := by
        have he := tab_spec M.omega (f:=fun _ => Boards M q) (V.const _)
        refine ⟨he.1,fun n => ?_⟩
        rw [he.2 _ n.ok]
        refine ⟨fun _ _ _ => ⟨M.empty,small_empty M,empty_sub _,0,fun y hy _ =>
          (mem_boards _ _).mpr hy.1⟩,?_⟩
        intro x hx _ _ _ _
        exact ⟨x,hx,fun _ _ _ _ => Iff.rfl,(mem_boards _ _).mpr hx.1⟩
      exact ⟨_,htx,fun _ _ _ => True.intro⟩
    by_cases hw : M.mem w U
    · have hc := ((mem_labels _ _ _ _).mp hw).1
      rcases dec p hp w hc with hd | hd
      · exact trivial_res.mono fun _ _ _ _ _ => (mem_labels _ _ _ _).mpr ⟨hc,hd⟩
      have ho := ku p hp _ (by cross311) hd
      refine ho.mono fun r hr' hneg _ hpos => ?_
      have hm := marked_place hr.loc hr'.1
      obtain ⟨x,_,_,hn,hx⟩ := meet_two (hr.regular r hr'.1) (whole_patch hm)
        hneg ((mem_labels _ _ _ _).mp hpos).2
      exact (hn hx).elim
    · exact trivial_res.mono fun _ _ _ h => (hw h).elim
  have hall := hl.intersect p hp check hk step
  refine hall.mono fun r hr' holds w h₁ h₂ => ?_
  rw [place_fixed hl.loc hp hr'] at h₁
  obtain ⟨i,hi⟩ := ((ht _).mp h₁).2
  have ans := holds i
  unfold check at ans
  rw [hi] at ans
  have hs : place M e c g r = place M e c g p := by
    apply M.ext
    intro z
    unfold place
    rw [mem_cut _ (by board311),mem_cut _ (by board311)]
    exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj =>
      by rw [agrees_fixed hl.loc.2.1 hr' j (hca j hj)]
  rw [hs]
  exact ans h₁ h₂

theorem Residual.and {P Q : M.obj → Prop} (hp : Residual M d a P)
    (hq : Residual M d a Q) : Residual M d a fun x => P x ∧ Q x := by
  obtain ⟨H,hH,hh⟩ := hp
  obtain ⟨J,hJ,hj⟩ := hq
  let fn (i : M.obj) := if lo (asN M i) = 0 then read M H (hi (asN M i)).v
    else read M J (hi (asN M i)).v
  obtain ⟨T,hT,he⟩ := map_exists M.omega (f:=fn) (by unfold fn; apply V.ite <;> obj311)
  refine ⟨T,⟨hT,fun n => ?_⟩,fun x hx htx => ⟨hh _ hx ?_,hj _ hx ?_⟩⟩
  · rw [he _ n.ok]
    unfold fn
    split
    · exact hH.2 _
    · exact hJ.2 _
  · intro i
    have h := htx (cp 0 i)
    rw [he _ (cp 0 i).ok] at h
    unfold fn at h
    rwa [asN_v,lo_cp,hi_cp,ite_eq_left rfl] at h
  · intro i
    have h := htx (cp 1 i)
    rw [he _ (cp 1 i).ok] at h
    unfold fn at h
    rwa [asN_v,lo_cp,hi_cp,ite_eq_right (show (1 : N M) ≠ 0 from sn 0)] at h

theorem cross_residual (hl : PinRules M q a d f L) (hr : PinRules M q b e g R)
    (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b)
    (ku : ToSlices M q a b c e g) (ku' : ToSlices M q b a c d f)
    (dl : ∀ p, ArrayOn M q p → Decided M d (place M d c f p) L)
    (dr : ∀ p, ArrayOn M q p → Decided M e (place M e c g p) R) :
    Residual M q M.empty (fun p => ¬ M.mem p (BadCross M q a b c d f L e g R)) := by
  have A := private_side hl hr (fun i h => ((hc i).mp h).1) ku dr
  have B := private_side hr hl (fun i h => ((hc i).mp h).2) ku' dl
  exact (A.and B).mono fun _ _ h hn => ((bad_cross_iff _ _ _ _ _ _ _ _ _ _ _).mp hn).2 h

end IU311Internal
