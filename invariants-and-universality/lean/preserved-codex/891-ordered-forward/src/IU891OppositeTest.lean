import IU891Assignment

/-! The second inversion test. The vertical null condition is expressed
directly on each actual oracle output in the printed weighted mixture. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def NullOutputs (b : Real M) (L : M.obj) :=
  ∀ t : Real M, ∀ e : N M, Fair M (fun z =>
    ¬ M.mem (M.ordered t.v (downReal M (join b z) e).v) L)

def Detect (M : Model.{u}) (L q d : M.obj) :=
  ∃ t v : Real M, M.mem t.v q ∧ below M (degree v) d ∧ M.mem (M.ordered t.v v.v) L

theorem detectD (L : M.obj) {q d : Γ → M.obj} (u : V A q) (g : V A d) :
    D A (fun z => Detect M L (q z) (d z)) := by
  apply D.exR
  apply D.exR
  have t := (RV.view (V.last A)).up
  have v := RV.view (V.last A.up)
  exact (t.v.mem u.up.up).and ((belowD (V.degree v) g.up.up).and
    ((t.v.ord v.v).mem (V.const L)))

theorem detect_mono {L : M.obj} (h : Detect M L q x) (b : below M x y) : Detect M L q y := by
  obtain ⟨u,v,w,r,t⟩ := h
  exact ⟨u,v,w,below_trans r b,t⟩

theorem avoid_each_class (ad : AD M) {L : M.obj} {b : Real M} (h : NullOutputs b L)
    (q : M.obj) (hq : M.mem q (IU882.Q M)) :
    Fair M (fun z => ¬ Detect M L q (degree (join b z))) := by
  obtain ⟨a,rfl⟩ := (IU882.q_spec q).mp hq
  let P := fun n : N M => fun z : Real M =>
    ¬ M.mem (M.ordered (downReal M a (lo n)).v (downReal M (join b z) (hi n)).v) L
  have d : dataD P := by
    intro Δ G i x u v
    exact (((downV (RV.const a) u.lo).v.ord
      (downV (joinV (RV.const b) v) u.hi).v).mem (V.const L)).neg
  apply (fair_all ad d (fun _ => h _ _)).mono
  rintro z g ⟨t,v,ht,hv,e⟩
  obtain ⟨x,eq,u⟩ := (IU882.cls_spec a _).mp ht
  have eq' := Real.ext eq
  subst x
  obtain ⟨i,hi⟩ := down_surj u.symm.le
  obtain ⟨j,hj⟩ := down_surj ((below_deg _ _).mp hv)
  have bad := g (cp i j)
  unfold P at bad
  rw [lo_cp,hi_cp,hi,hj] at bad
  exact bad e

theorem opposite_target (ad : AD M) (u : T.cat i) (v : T.site j t)
    (l : i < j) {L : M.obj} (h : NullOutputs (T.par j t) L) :
    Big M T.full (fun y => ¬ Detect M L (read M (coord T.w T.n i) y)
      (read M (position T.w T.n j t) y)) := by
  let P := fun y => ¬ Detect M L (read M (coord T.w T.n i) y)
    (read M (position T.w T.n j t) y)
  have d : D (base M) P :=
    (detectD L ((V.const _).rd (V.root M)) ((V.const _).rd (V.root M))).neg
  change Big M (wordLaw T.w T.n) P
  rw [read_event T.valid d]
  rw [pair_at T.valid l v.1 (P:=fun x y => ¬ Detect M L x (read M y t))
    (fun a b => (detectD L a (b.rd (V.const t))).neg) (by
      intro q hq
      have b := (mem_tuples _ _ _).mpr hq
      rw [mem_cut _ d,and_iff_right b]
      unfold P
      rw [position_read hq,coord,rd_graph ((V.root M).rd (V.const _)) b])]
  apply (T.valid _ u.1).2.all
  intro q hq
  have e := (detectD L (V.const q) (V.root M)).neg
  exact (row_eval T.valid v.1 (T.random _ v.1 v.2.1) v.2.2 e).mp
    ((translated_event (row_translated v) e).mpr
      (avoid_each_class ad h _ ((T.category _ u.1 u.2).domain ▸ hq)))

theorem opposite_filter (ad : AD M) {F L : M.obj}
    (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (u : T.cat i) (v : T.site j t) (l : i < j) (h : NullOutputs (T.par j t) L) :
    Big M W.full (fun p => ¬ Detect M L (read M (coord T.w T.n i) (read M F p))
      (read M (position T.w T.n j t) (read M F p))) :=
  (keep_event (wordUltra W.valid) (wordUltra T.valid) r
    (detectD L ((V.const _).rd (V.root M)) ((V.const _).rd (V.root M))).neg).mp
    (opposite_target ad u v l h)

end IU891.Ordered
