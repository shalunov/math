import IU311Readout
import J821Category
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def padReal (M : Model.{u}) (p : M.obj) :=
  cut M M.omega (fun a => Digit M p (lo (asN M a)) (hi (asN M a)))

theorem vPadReal {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} (hf : V A f) :
    V A (fun s => padReal M (f s)) := by
  unfold padReal Digit
  obj311

theorem padReal_valid (p : M.obj) : M.mem (padReal M p) (Cantor M) := by
  apply (M.power_spec _ _).mpr
  intro a h
  unfold padReal Digit at h
  rw [mem_cut _ (by obj311)] at h
  exact h.1

theorem padReal_bit (p : M.obj) (i j : N M) :
    M.mem (cp i j).v (padReal M p) ↔ Digit M p i j := by
  unfold padReal Digit
  rw [mem_cut _ (by obj311),and_iff_right (cp i j).ok,asN_v,lo_cp,hi_cp]

theorem padReal_inj {p q : M.obj} (hp : Pad M p) (hq : Pad M q)
    (e : padReal M p = padReal M q) : p = q := by
  apply On.ext hp.1 hq.1
  intro a ha
  let i : N M := ⟨a,ha⟩
  have bits (j : N M) : Digit M p i j ↔ Digit M q i j := by
    rw [← padReal_bit,← padReal_bit,e]
  have pres : read M p i.v ≠ blank M ↔ read M q i.v ≠ blank M :=
    ⟨fun h => ((bits 0).mp ⟨h,.inl rfl⟩).1,fun h => ((bits 0).mpr ⟨h,.inl rfl⟩).1⟩
  by_cases no : read M p i.v = blank M
  · exact no.trans (Classical.byContradiction fun h => (pres.mpr (Ne.symm h)) no)
  have rp := ((letter_iff _ _).mp (hp.2 _ i.ok)).resolve_right no
  have rq := ((letter_iff _ _).mp (hq.2 _ i.ok)).resolve_right (pres.mp no)
  exact near_all rp rq fun _ j _ => (digit_bit _ _ _ rp).symm.trans
    ((bits (S j)).trans (digit_bit _ _ _ rq))

/-- The chart interface concerns the marked space alone. In particular
neither the relation nor the selected map figures in its hypotheses. -/
structure Chart (M : Model.{u}) (d u c : M.obj) : Prop where
  graph : On M (Boards M d) c
  valid : ∀ x, Fits M d u x → M.mem (read M c x) (Cantor M)
  inject : ∀ x y, Fits M d u x → Fits M d u y → read M c x = read M c y → x = y
  onto : ∀ r : Real M, ∃ x, Fits M d u x ∧ read M c x = r.v
  cont : ∀ x, Fits M d u x → ∀ w, IU821FO.InCyl (view M (read M c x)) w →
    ∃ a, Small M a ∧ M.sub a d ∧ ∃ l : N M, ∀ y, Fits M d u y → cylinder M a l x y →
      IU821FO.InCyl (view M (read M c y)) w
  image : ∀ x, Fits M d u x → ∀ a, Small M a → M.sub a d → ∀ l : N M,
    ∃ w, ∀ r : Real M, IU821FO.InCyl r w → ∃ y, Fits M d u y ∧ cylinder M a l x y ∧
      read M c y = r.v

variable {d u c : M.obj}

theorem chart_generic (hc : Chart M d u c) {D : Real M} (hd : IU821FO.Dense D) :
    Residual M d u fun x => IU821FO.AllOpen D (view M (read M c x)) := by
  let test (i : M.obj) := cut M (Boards M d) fun x =>
    IU821FO.OpenAt D (asN M i) (view M (read M c x))
  have vt : V (base M) test := by
    unfold test
    apply vCut (V.const _)
    apply IU821FO.openD (RV.const _) _ (RV.view _)
    all_goals obj311
  obtain ⟨G,hG,he⟩ := map_exists M.omega vt
  have spec (i : N M) (x) (hx : Fits M d u x) :
      M.mem x (read M G i.v) ↔ IU821FO.OpenAt D i (view M (read M c x)) := by
    rw [he _ i.ok]
    unfold test
    rw [asN_v,mem_cut _ (by apply IU821FO.openD (RV.const _) (Num.const _) (RV.view _); obj311),
      and_iff_right ((mem_boards _ _).mpr hx.1)]
  refine ⟨G,⟨hG,fun i => ⟨?_,?_⟩⟩,fun x hx hp i => (spec i x hx).mp (hp i)⟩
  · intro x hx hh
    obtain ⟨w,hm,hw⟩ := (spec i _ hx).mp hh
    obtain ⟨a,ha,ad,l,h⟩ := hc.cont _ hx _ hw
    exact ⟨a,ha,ad,l,fun y hy cy => (spec i _ hy).mpr ⟨w,hm,h y hy cy⟩⟩
  · intro x hx a ha ad l
    obtain ⟨w,hw⟩ := hc.image _ hx a ha ad l
    obtain ⟨r,hr,hh⟩ := hd i w
    obtain ⟨y,hy,cy,ey⟩ := hw r hr
    exact ⟨y,hy,cy,(spec i _ hy).mpr (by rwa [ey,view_eq])⟩


def coded (M : Model.{u}) (d u c R : M.obj) :=
  cut M (PairBound M (Cantor M) (Cantor M)) fun z =>
    ∃ x p, Fits M d u x ∧ Pad M p ∧ M.atPair R x p ∧
      z = M.ordered (read M c x) (padReal M p)

theorem coded_iff (hc : Chart M d u c) (R z : M.obj) :
    M.mem z (coded M d u c R) ↔ ∃ x p, Fits M d u x ∧ Pad M p ∧ M.atPair R x p ∧
      z = M.ordered (read M c x) (padReal M p) := by
  unfold coded Sets.atPair
  rw [mem_cut _ (by repeat' first | with_reducible apply vPadReal | s311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,p,hx,_,_,rfl⟩ := h
  exact pair_mem (hc.valid _ hx) (padReal_valid p)

def undo (M : Model.{u}) (z : M.obj) :=
  pick M.empty fun p => Pad M p ∧ padReal M p = z

theorem undo_valid {p : M.obj} (hp : Pad M p) : undo M (padReal M p) = p :=
  pick_spec ⟨hp,rfl⟩ fun _ h => padReal_inj h.1 hp h.2

/-- A single call to the actual public arbitrary-model selector. Its
input is the coded relation of this one marked board, with no lifts
in any family of exceptional sets. -/
theorem marked_graph (ad : AD M) (hc : Chart M d u c) (R : M.obj)
    (total : ∀ x, Fits M d u x → ∃ p, Pad M p ∧ M.atPair R x p) :
    ∃ g, On M (Boards M d) g ∧ Residual M d u (fun x => M.atPair R x (read M g x)) := by
  have typed : IU821FO.Typed M (coded M d u c R) := by
    intro z hz
    obtain ⟨x,p,hx,_,_,rfl⟩ := (coded_iff hc _ _).mp hz
    obtain ⟨a,ha⟩ := (real_iff _ _).mp (hc.valid x hx)
    obtain ⟨b,hb⟩ := (real_iff _ _).mp (padReal_valid p)
    exact ⟨a,b,by rw [ha,hb]⟩
  have covers : IU821FO.Total M (coded M d u c R) := by
    intro a
    obtain ⟨x,hx,he⟩ := hc.onto a
    obtain ⟨p,hp,h⟩ := total _ hx
    obtain ⟨b,hb⟩ := (real_iff _ _).mp (padReal_valid p)
    exact ⟨b,(coded_iff hc _ _).mpr ⟨_,_,hx,hp,h,by rw [he,hb]⟩⟩
  obtain ⟨G,_,D,bor,dense,success⟩ :=
    IU821FO.printed_local_selection_category_821 M ad _ typed covers
  obtain ⟨g,hg,he⟩ := map_exists (Boards M d)
    (f:=fun x => undo M (read M G (read M c x)))
    (by unfold undo; repeat' first | with_reducible apply V.pick |
      with_reducible apply vPadReal | step311)
  refine ⟨g,hg,(chart_generic hc dense).mono fun x hx hx' => ?_⟩
  obtain ⟨a,ea⟩ := (real_iff _ _).mp (hc.valid _ hx)
  rw [ea,view_eq] at hx'
  obtain ⟨b,hb⟩ := bor.2.1 a
  have eb : read M G a.v = b.v := by
    apply pick_spec (p:=M.atPair G a.v) (y:=b.v) hb
    intro z hz
    obtain ⟨i,j,e,_⟩ := (bor.1 _).mp hz
    obtain ⟨hi,hj⟩ := op_inj e
    have e' := Real.ext hi
    subst i
    exact hj.trans (bor.2.2 a j b (by unfold IU821FO.Rel; rw [← hj]; exact hz) hb)
  obtain ⟨y,p,hy,hp,hr,eq⟩ := (coded_iff hc _ _).mp (success a b hx' hb)
  obtain ⟨ey,ep⟩ := op_inj eq
  obtain rfl := hc.inject x y hx hy (ea.trans ey)
  rwa [he _ ((mem_boards _ _).mpr hx.1),ea,eb,ep,undo_valid hp]

def MarkedBP (M : Model.{u}) (d u : M.obj) :=
  ∀ R, D (base M) R → FibreBP M d u R

theorem chart_selection (ad : AD M) (hc : Chart M d u c) (bp : MarkedBP M d u) :
    LocalSelection M d u := by
  intro R typed total
  obtain ⟨g,hg,hs⟩ := marked_graph ad hc R (by
    intro x hx
    obtain ⟨p,hp⟩ := total _ hx
    obtain ⟨a,b,e,_,hb⟩ := typed _ hp
    exact ⟨p,(op_inj e).2.symm ▸ hb,hp⟩)
  exact ⟨g,hg,hs,fun _ _ _ => bp _ (by obj311)⟩

theorem labels_from_AD (ad : AD M) (hc : Chart M d u c) (bp : MarkedBP M d u)
    (regular : CategoryRules M d u) (hm : Mark M d u) {L : M.obj} (hl : BoardList M d L) :
    Xh M (Labels M d u L) :=
  labels_countable regular hm hl (chart_selection ad hc bp)

end IU311Internal
