import IU881MotionWords
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable (T₁ : Motion l m)

def chosen (a c : N M) (x : Real M) :=
  estimate d T₁ (label d T₁ x) a c (observes d x)

theorem chosen_unit (ad : AD M) (h : Level k a) (u : belowWord m a c) (x : Real M) :
    M.mem (chosen d T₁ a c x) (NumberCuts M) ∧ M.sub (chosen d T₁ a c x) (CutOne M) := by
  have g := law_unit d ad (entry (bank_labels d T₁).1 (label d T₁ x)) h u
  exact ⟨g.r.cut _,g.b _⟩

theorem inclusion (ad : AD M) (e : fullEvent M d.μ (joint d T₁)) (x : Real M)
    (v : M.mem x.v (joint d T₁)) (t : M.mem x.v (support d (rectangles d T₁)))
    {c' : N M} (h : Level k a) (h' : Level k b) (u : belowWord m a c) (u' : belowWord m b c')
    (i : matched T₁ a b) (y : matched T₁ c c') (o : InCyl x a) :
    M.sub (chosen d T₁.inv b c' (T₁.go x)) (chosen d T₁ a c x) := by
  intro z hz
  have g := chosen_unit d T₁.inv ad h' u' (T₁.go x)
  let q := qRead M z
  have w : qCode q = z := qCode_read (((numerical_cut_spec _).mp g.1).1 _ hz)
  have p : cutHas (chosen d T₁.inv b c' (T₁.go x)) q := by rwa [cutHas,w]
  obtain ⟨s,f,r⟩ := numerical_cut_round g.1 p
  apply Classical.byContradiction
  intro bad
  apply ((clopenDiff_spec _ _ _).mp t).2
  apply (tapeSet_real (tape_ex (dust_code d (rectangles_code d T₁))) x).mpr
  let j := label d T₁ x
  let k' := label d T₁.inv (T₁.go x)
  refine ⟨cp (cp (cp a b) (cp c c')) (cp (cp j k') (cp (cp q.num q.den) (cp s.num s.den))),?_⟩
  unfold dust
  rw [rect_code]
  have n := rect_null d T₁ ad e j k' h h' u u' i y r (g.2 _ f)
  exact ⟨n.1,n.2,(tapeSet_real (rect_region d T₁ _ _ _ _ _ _ _ _) _).mpr
    ⟨v,o,rfl,rfl,by rw [cutHas,w]; exact bad,f⟩⟩

def side := TapeMeet M (core d (bank d T₁) l m) (support d (rectangles d T₁))

def commonSet := TapeMeet M (joint d T₁) (TapeMeet M (side d T₁) (T₁.pull (side d T₁.inv)))

theorem side_mass (ad : AD M) : fullEvent M d.μ (side d T₁) :=
  full_meet_event d.m (core_full d ad (bank_labels d T₁).1 l T₁.pos)
    (support_full d (rectangles_code d T₁))

theorem common_full (ad : AD M) (e : eligible d T₁) : fullEvent M d.μ (commonSet d T₁) :=
  full_meet_event d.m (joint_full d T₁ e)
    (full_meet_event d.m (side_mass d T₁ ad) (T₁.full d.m (side_mass d T₁.inv ad)))

theorem common_inv (x : Real M) :
    M.mem (T₁.go x).v (commonSet d T₁.inv) ↔ M.mem x.v (commonSet d T₁) := by
  simp only [commonSet,tapeMeet_spec,Motion.mem,joint_inv]
  rw [show T₁.inv.go (T₁.go x) = x from T₁.undo x,show T₁.inv.inv = T₁ from rfl]
  exact and_congr_right (fun _ => and_comm)

theorem eligible_inv (e : eligible d T₁) : eligible d T₁.inv := by
  obtain ⟨U,v,h⟩ := e
  refine ⟨T₁.inv.pull U,T₁.inv.full d.m v,fun x t => ?_⟩
  have g := (h _ ((T₁.inv.mem U x).mp t)).symm
  rw [show T₁.go (T₁.inv.go x) = x from T₁.redo x] at g
  exact g

theorem matched_inv (h : matched T₁ a b) : matched T₁.inv b a := by
  intro x
  have v := (h (T₁.back x)).symm
  rw [T₁.redo] at v
  exact v

theorem agreement (ad : AD M) (e : eligible d T₁) (x : Real M)
    (v : M.mem x.v (commonSet d T₁)) (h : Level (start l m k) a) (u : belowWord m a c)
    (o : InCyl x a) :
    chosen d T₁ a c x = chosen d T₁.inv (T₁.image a) (T₁.image c) (T₁.go x) := by
  rw [commonSet,tapeMeet_spec,tapeMeet_spec,T₁.mem,side,side,tapeMeet_spec,tapeMeet_spec] at v
  obtain ⟨r,⟨_,p⟩,_,q⟩ := v
  have g := T₁.mapsLevel h
  have f := T₁.mapsChild h u
  have i := T₁.mapsWord h
  have y := T₁.mapsWord (at_next h u)
  have z := inclusion d T₁.inv ad (joint_full d _ (eligible_inv d T₁ e)) (T₁.go x)
    ((joint_inv d T₁ x).mpr r) q g h f u (matched_inv T₁ i) (matched_inv T₁ y) ((i x).mp o)
  rw [show T₁.inv.go (T₁.go x) = x from T₁.undo x] at z
  exact eqSub z (inclusion d T₁ ad (joint_full d T₁ e) x r p h g u f i y o)

end IU881.Freeze.Block
