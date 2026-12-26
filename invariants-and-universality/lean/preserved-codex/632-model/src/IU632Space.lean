import IU632Model
import IU632S3

/-! A/F as a set of classes of actual graphs on the internal omega. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def box (M : Model.{u}) := M.power (M.power (M.power M.omega))
def wordOK (M : Model.{u}) (w : M.obj) := Graph (val M w) w ∧ Admissible (val M w)

theorem d_word {Γ : Type u} {A : Ctx M Γ} {w : Γ → M.obj} (h : V A w) :
    D A (fun t => wordOK M (w t)) :=
  (D.graph (FnV.rd h) h).and (definableAdmissible (FnV.rd h))

def orbit (p : Fn M) := pick M.empty fun c =>
  ∀ w, M.mem w c ↔ wordOK M w ∧ F p (val M w)

theorem v_orbit {Γ : Type u} {A : Ctx M Γ} {p : Γ → Fn M} (d : FnV A p) :
    V A (fun t => orbit (p t)) := by
  apply V.pick (r:=fun t c => ∀ w, M.mem w c ↔ wordOK M w ∧ F (p t) (val M w)) (V.const _)
  apply D.all
  apply D.iff
  · fo
  exact (d_word (V.last _)).and (definableF d.up.up (FnV.rd (V.last _)))

theorem mem_orbit {p : Fn M} (h : Inside p) (w : M.obj) :
    M.mem w (orbit p) ↔ wordOK M w ∧ F p (val M w) := by
  obtain ⟨c,hc⟩ := sep (M:=M) (box M) (p:=fun v => wordOK M v ∧ F p (val M v))
    ((d_word (V.root M)).and (definableF (FnV.fixed h) (FnV.rd (V.root M))))
  have hk (v) : M.mem v c ↔ wordOK M v ∧ F p (val M v) :=
    (hc v).trans ⟨And.right,fun e => ⟨graph_bound e.1.1,e⟩⟩
  have eq : orbit p = c := pick_spec hk (fun z hz => M.ext _ _ fun i => (hz i).trans (hk i).symm)
  rw [eq]
  exact hk w

theorem word_ok {p : Fn M} (hp : Inside p) (ha : Admissible p) :
    wordOK M (graphOf p) := by
  unfold wordOK
  rw [hp.graph.fun_eq]
  exact ⟨hp.graph,ha⟩

theorem orbit_eq {p q : Fn M} (hp : Inside p) (hq : Inside q) (ha : Admissible q) :
    orbit p = orbit q ↔ F p q := by
  constructor
  · intro e
    have h : M.mem (graphOf q) (orbit p) := by
      rw [e,mem_orbit hq]
      exact ⟨word_ok hq ha,by rw [hq.graph.fun_eq]; exact F.refl q⟩
    have k := ((mem_orbit hp _).mp h).2
    rwa [hq.graph.fun_eq] at k
  · intro u
    apply M.ext
    intro w
    rw [mem_orbit hp,mem_orbit hq]
    exact ⟨fun h => ⟨h.1,u.symm.trans h.2⟩,fun h => ⟨h.1,u.trans h.2⟩⟩

theorem orbit_s3 {p q : Fn M} (hp : Inside p) (hq : Inside q)
    (ha : Admissible p) (hb : Admissible q) :
    orbit p = orbit q ↔ S3Tail p q := (orbit_eq hp hq hb).trans (F_iff_S3Tail ha hb)

def space (M : Model.{u}) := pick M.empty fun s =>
  ∀ a, M.mem a s ↔ ∃ p : Fn M, Inside p ∧ Admissible p ∧ a = orbit p

theorem mem_space (M : Model.{u}) (a : M.obj) : M.mem a (space M) ↔
    ∃ p : Fn M, Inside p ∧ Admissible p ∧ a = orbit p := by
  obtain ⟨A,hA⟩ := sep (M:=M) (box M) (d_word (V.root M))
  obtain ⟨s,hs⟩ := IU823FO.replace A (v_orbit (FnV.rd (V.root M)))
  have hk (b) : M.mem b s ↔ ∃ p : Fn M, Inside p ∧ Admissible p ∧ b = orbit p := by
    rw [hs]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨_,hg,ha⟩ := (hA w).mp hw
      exact ⟨_,⟨_,hg⟩,ha,rfl⟩
    · rintro ⟨p,hp,ha,rfl⟩
      exact ⟨graphOf p,(hA _).mpr ⟨graph_bound hp.graph,word_ok hp ha⟩,
        by rw [hp.graph.fun_eq]⟩
  have eq : space M = s := pick_spec hk (fun z hz => M.ext _ _ fun i => (hz i).trans (hk i).symm)
  rw [eq]
  exact hk a

end InvariantsUniversality.Chapter6.InternalJ
