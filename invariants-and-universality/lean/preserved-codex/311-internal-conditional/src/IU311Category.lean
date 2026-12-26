import IU311Marked
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Available (M : Model.{u}) (d u L w : M.obj) :=
  Residual M d u fun x => M.mem w (read M L x)
def Labels (M : Model.{u}) (d u L : M.obj) :=
  cut M (Cantor M) (Available M d u L)

variable {Γ : Type u} {A : Ctx M Γ} {a b c e : Γ → M.obj}
theorem dAvailable (ha : V A a) (hb : V A b) (hc : V A c) (he : V A e) :
    D A (fun t => Available M (a t) (b t) (c t) (e t)) :=
  dResidual ha hb (he.up.mem (hc.up.rd (V.last _)))

theorem vLabels (ha : V A a) (hb : V A b) (hc : V A c) :
    V A (fun t => Labels M (a t) (b t) (c t)) :=
  vCut (V.const _) (dAvailable ha.up hb.up hc.up (V.last _))

theorem mem_labels (d u L w : M.obj) :
    M.mem w (Labels M d u L) ↔ M.mem w (Cantor M) ∧ Available M d u L w :=
  mem_cut _ (dAvailable (V.const _) (V.const _) (V.const _) (V.root M)) _

def Patch (M : Model.{u}) (d u U : M.obj) :=
  OpenRel M d u U ∧ ∃ x, Fits M d u x ∧ M.mem x U

/-- The countable intersection input ranges over a single definable
predicate with two object variables. Its index runs over M.omega. -/
def OmegaMeet (M : Model.{u}) (d u : M.obj) :=
  ∀ R : M.obj → M.obj → Prop, D (base M).up (fun t => R t.1 t.2) →
    (∀ i : N M, Residual M d u (R i.v)) →
      Residual M d u (fun x => ∀ i : N M, R i.v x)

def BaseOf (M : Model.{u}) (d u B : M.obj) :=
  On M M.omega B ∧ ∀ U, Patch M d u U →
    ∃ i : N M, Patch M d u (read M B i.v) ∧
      ∀ x, Fits M d u x → M.mem x (read M B i.v) → M.mem x U

structure CategoryRules (M : Model.{u}) (d u : M.obj) : Prop where
  base_exists : ∃ B, BaseOf M d u B
  hit : ∀ U, Patch M d u U → ∀ G H, Tests M d u G → Tests M d u H →
    ∃ x, Fits M d u x ∧ M.mem x U ∧ Pass M G x ∧ Pass M H x
  omegaMeet : OmegaMeet M d u

/-- Single-relation input for the local uniformization owner.
Only relative Baire regularity of coordinate fibres is used. -/
def LiftOn (M : Model.{u}) (d u R g : M.obj) :=
  On M (Boards M d) g ∧ Residual M d u (fun x => M.atPair R x (read M g x)) ∧
  ∀ i : N M, ∀ w, M.mem w (Cantor M) → ∃ U, OpenRel M d u U ∧
    Residual M d u (fun x => read M (read M g x) i.v = w ↔ M.mem x U)

def LocalSelection (M : Model.{u}) (d u : M.obj) :=
  ∀ R, (∀ t, M.mem t R → ∃ x p, t = M.ordered x p ∧ Fits M d u x ∧ Pad M p) →
    (∀ x, Fits M d u x → ∃ p, M.atPair R x p) → ∃ g, LiftOn M d u R g

theorem one_lift {d u L : M.obj} (sel : LocalSelection M d u) (hl : BoardList M d L) :
    ∃ g, LiftOn M d u (enumerators M d u L) g := by
  apply sel _ _ (enum_total hl)
  intro t ht
  obtain ⟨x,p,h,hx,hp,_⟩ := (enum_spec _ _ _ _).mp ht
  exact ⟨x,p,h,hx,hp⟩

variable {d u L g B w : M.obj}

theorem whole_patch (h : Mark M d u) : Patch M d u (Boards M d) := by
  obtain ⟨_,x,hx⟩ := h
  exact ⟨fun _ _ _ => ⟨M.empty,small_empty M,empty_sub _,0,fun y hy _ =>
    (mem_boards _ _).mpr hy.1⟩,x,hx,(mem_boards _ _).mpr hx.1⟩

theorem meet_two {P Q : M.obj → Prop} (hd : CategoryRules M d u) {U : M.obj}
    (ho : Patch M d u U) (hp : Residual M d u P) (hq : Residual M d u Q) :
    ∃ x, Fits M d u x ∧ M.mem x U ∧ P x ∧ Q x := by
  obtain ⟨G,hG,hp⟩ := hp
  obtain ⟨H,hH,hq⟩ := hq
  obtain ⟨x,hx,hU,hg,hh⟩ := hd.hit U ho G H hG hH
  exact ⟨x,hx,hU,hp _ hx hg,hq _ hx hh⟩

theorem meet_three {P Q R : M.obj → Prop} (hd : CategoryRules M d u) (hm : Mark M d u)
    (hp : Residual M d u P) (hq : Residual M d u Q) (hr : Residual M d u R) :
    ∃ x, Fits M d u x ∧ P x ∧ Q x ∧ R x := by
  obtain ⟨G,hG,hp⟩ := hp
  obtain ⟨H,hH,hq⟩ := hq
  obtain ⟨J,hJ,hr⟩ := hr
  let f (i : M.obj) := if lo (asN M i) = 0 then read M H (hi (asN M i)).v
    else read M J (hi (asN M i)).v
  obtain ⟨T,hT,he⟩ := map_exists M.omega (f:=f) (by unfold f; apply V.ite <;> obj311)
  have ht : Tests M d u T := by
    refine ⟨hT,fun n => ?_⟩
    rw [he _ n.ok]
    unfold f
    split
    · exact hH.2 _
    · exact hJ.2 _
  obtain ⟨x,hx,_,hg,htx⟩ := hd.hit _ (whole_patch hm) G T hG ht
  refine ⟨x,hx,hp _ hx hg,hq _ hx ?_,hr _ hx ?_⟩
  · intro i
    have h := htx (cp 0 i)
    rw [he _ (cp 0 i).ok] at h
    unfold f at h
    rwa [asN_v,lo_cp,hi_cp,ite_eq_left rfl] at h
  · intro i
    have h := htx (cp 1 i)
    rw [he _ (cp 1 i).ok] at h
    unfold f at h
    rwa [asN_v,lo_cp,hi_cp,ite_eq_right (show (1 : N M) ≠ 0 from sn 0)] at h

def Recorded (M : Model.{u}) (d u L g B : M.obj) (k : N M) (w : M.obj) :=
  M.mem w (Labels M d u L) ∧ Patch M d u (read M B (hi k).v) ∧
  Residual M d u (fun x => M.mem x (read M B (hi k).v) →
    read M (read M g x) (lo k).v = w)

theorem recorded_unique (hd : CategoryRules M d u) {k : N M} {z : M.obj}
    (h : Recorded M d u L g B k w) (h' : Recorded M d u L g B k z) :
    w = z := by
  obtain ⟨_,_,hU,hw,hz⟩ := meet_two hd h.2.1 h.2.2 h'.2.2
  exact (hw hU).symm.trans (hz hU)

theorem recorded_exists (hd : CategoryRules M d u) (hm : Mark M d u)
    (hg : LiftOn M d u (enumerators M d u L) g) (hb : BaseOf M d u B)
    (hw : M.mem w (Labels M d u L)) : ∃ k, Recorded M d u L g B k w := by
  obtain ⟨hc,ha⟩ := (mem_labels _ _ _ _).mp hw
  apply Classical.byContradiction
  intro no
  have hs (i : N M) : Residual M d u (fun x => read M (read M g x) i.v ≠ w) := by
    obtain ⟨U,hu,he⟩ := hg.2.2 i _ hc
    refine he.mono fun x hx e eq => no ?_
    obtain ⟨j,hj,hU⟩ := hb.2 U ⟨hu,x,hx,e.mp eq⟩
    refine ⟨cp i j,hw,?_,?_⟩
    · rwa [hi_cp]
    · rw [hi_cp,lo_cp]
      exact he.mono fun y hy ey hh => ey.mpr (hU _ hy hh)
  have all := hd.omegaMeet (fun i x => read M (read M g x) i ≠ w) (by board311) hs
  obtain ⟨x,_,hx,hxw,hh⟩ := meet_three hd hm hg.2.1 ha all
  obtain ⟨_,_,hr⟩ := (enum_pair _ _ _ _ _).mp hx
  obtain ⟨i,hi⟩ := ((hr _).mp hxw).2
  exact hh i hi

theorem recorded_def (d u L g B : M.obj) :
    D (base M).up (fun t => Recorded M d u L g B (asN M t.1) t.2) := by
  unfold Recorded Patch
  repeat' first | with_reducible apply vLabels | with_reducible apply dResidual |
    with_reducible apply dOpen | sBoard

theorem labels_countable (hd : CategoryRules M d u) (hm : Mark M d u)
    (hl : BoardList M d L) (hs : LocalSelection M d u) :
    Xh M (Labels M d u L) := by
  obtain ⟨g,hg⟩ := one_lift hs hl
  obtain ⟨B,hb⟩ := hd.base_exists
  let f (k : M.obj) := pick (blank M) (Recorded M d u L g B (asN M k))
  obtain ⟨p,hp,he⟩ := map_exists M.omega (f:=f)
    (V.pick (V.const _) (recorded_def d u L g B))
  have at_index (i : N M) : read M p i.v = blank M ∨ M.mem (read M p i.v) (Labels M d u L) := by
    rw [he _ i.ok]
    unfold f pick
    split
    · rename_i hf
      exact .inr hf.choose_spec.1.1
    · exact .inl rfl
  refine ⟨p,⟨hp,?_⟩,fun x => ?_⟩
  · intro i hi
    apply (letter_iff _ _).mpr
    exact (at_index ⟨i,hi⟩).elim Or.inr (fun h => .inl ((mem_labels _ _ _ _).mp h).1)
  · constructor
    · intro hx
      obtain ⟨i,r⟩ := recorded_exists hd hm hg hb hx
      refine ⟨((mem_labels _ _ _ _).mp hx).1,i,?_⟩
      rw [he _ i.ok]
      unfold f
      rw [asN_v]
      exact pick_spec r (fun _ hr => recorded_unique hd hr r)
    · rintro ⟨hx,i,rfl⟩
      exact (at_index i).resolve_left (fun e => blank_invalid M (e ▸ hx))

end IU311Internal
