import RevealSigma
/-! Pull arbitrary internally Borel tests through the literal J821 graph. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

theorem cyl_event (w : N M) : Event M (fun x => InCyl x w) := by
  apply inter_event (F:=fun i x => i < lo w → bit x i = bool (look w i))
  · exact fun i x => (i.lt (Num.const _)).imp
      ((bitD x i).eq (((Num.const w).look i).bool))
  intro i
  by_cases l : i < lo w
  · exact (bit_event i (bool (look w i))).congr fun _ => (imp_iff_right l).symm
  exact (event_const M True).congr fun _ => iff_of_true trivial (fun e => (l e).elim)

theorem open_event (C : Real M) (j : N M) : Event M (OpenAt C j) := by
  apply union_event (F:=fun w x => Mark C j w ∧ InCyl x w)
  · exact fun w x => (markD (RV.const C) (Num.const j) w).and (inCylD x w)
  exact fun w => (event_const M _).and (cyl_event w)

theorem obs_event (h : Borel G C) (i : N M) : Event M (fun x => bit (obs G x) i = 1) := by
  let F := fun j x => ∀ k, OpenAt C (cp i (cp j k)) x
  have t : Tests M F := by
    intro Δ A j x u v
    apply D.allN
    exact openD (RV.const C) ((Num.const i).cp (u.up.cp (Num.norm (V.last A)))) v.up
  have v : ∀ j, Event M (F j) := fun j =>
    inter_event (F:=fun k => OpenAt C (cp i (cp j k)))
      (fun k x => openD (RV.const C) ((Num.const i).cp ((Num.const j).cp k)) x)
      (fun _ => open_event _ _)
  exact (union_event t v).congr fun x => (((read_rel h.1).mp (obs_rel h x)) i).symm

def pre (G a : M.obj) := cell (M:=M) fun x => M.mem (obs G x).v a
theorem preV (G : M.obj) (u : V A f) : V A fun t => pre G (f t) :=
  cellV (Q:=fun t x => M.mem (obs G x).v (f t))
    ((obsV G (RV.view (V.last A.up))).v.mem u.up.up)
theorem pre_cell (G : M.obj) {p : Real M → Prop} (h : Test M p) :
    pre G (cell p) = cell (M:=M) (fun x => p (obs G x)) := by
  unfold pre
  exact congrArg cell (funext fun _ => propext (cell_mem h _))
theorem pre_mem (G a : M.obj) (x : Real M) :
    M.mem x.v (pre G a) ↔ M.mem (obs G x).v a :=
  cell_mem (fun u => (obsV G u).v.mem (V.const a)) x

theorem pull_closed (h : Borel G C) {s : M.obj} (u : SigmaBits M s) :
    ∃ z, SigmaBits M z ∧ ∀ a, M.mem a z ↔
      M.mem a (M.power (M.power M.omega)) ∧ M.mem (pre G a) s := by
  obtain ⟨z,e⟩ := sep (M.power (M.power M.omega)) ((preV G (V.root M)).mem (V.const s))
  have enter {p : Real M → Prop} (v : Test M p)
      (l : M.mem (cell (M:=M) (fun x => p (obs G x))) s) : M.mem (cell p) z :=
    (e _).mpr ⟨(M.power_spec _ _).mpr (cell_sub v),by rwa [pre_cell G v]⟩
  refine ⟨z,⟨fun _ t => ((e _).mp t).1,enter (all_event M).1 u.2.1,
    fun i => enter (coord_event i).1 ((obs_event h i).2.2 s u),?_,?_,?_⟩,e⟩
  · intro a t
    apply enter (fun x => (x.v.mem (V.const _)).neg)
    have v := u.2.2.2.1 _ (((e _).mp t).2)
    simpa only [pre_mem] using v
  · intro a b t l
    apply enter (fun x => (x.v.mem (V.const _)).and (x.v.mem (V.const _)))
    have v := u.2.2.2.2.1 _ _ (((e _).mp t).2) (((e _).mp l).2)
    simpa only [pre_mem] using v
  intro f t
  have d : Test M (fun x => ∃ i : N M, M.mem x.v (read M f i.v)) := by
    intro Δ A x v
    apply D.exN
    exact v.up.v.mem ((V.const f).rd (Num.norm (V.last A)).v)
  apply enter d
  obtain ⟨g,k⟩ := seq_exists M (f:=fun i => pre G (read M f i.v))
    (preV _ ((V.const f).rd (Num.norm (V.root M)).v))
  have v := u.2.2.2.2.2 g (fun i => by rw [k];exact ((e _).mp (t i)).2)
  simpa only [k,pre_mem] using v

theorem Event.pull {p : Real M → Prop} (v : Event M p) (h : Borel G C) :
    Event M (fun x => p (obs G x)) := by
  apply make_event (p:=fun x => p (obs G x)) (fun x => v.1 (obsV G x))
  intro s u
  obtain ⟨z,t,e⟩ := pull_closed h u
  have r := ((e _).mp (v.2.2 z t)).2
  rwa [pre_cell G v.1] at r
end IURevealed
