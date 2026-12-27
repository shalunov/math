import IU8101PStream
import IU8101Boxes
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def space (M : Model.{u}) (Y d : M.obj) : Chart M where
  X := Pt M Y
  addr := Subtype.val
  box := Y
  bound := Subtype.property
  near := fun x y n => Close M d n x.val y.val

variable {Y d c R μ E : M.obj}

theorem code_stream (p : Polish M Y d c R) :
    Stream (space M Y d) (code M d c) := by
  refine ⟨fun v => codeV (V.const _) (V.const _) v,fun _ => code_real _ _ _ _,fun i => ?_⟩
  apply test_open ((V.const i.v).mem (codeV (V.const _) (V.const _) (V.root M)))
  intro x h
  have b := (mem_code _ _ _ _ _).mp h
  rw [asN_v] at b
  obtain ⟨n,u⟩ := ball_open p.dist x.property (p.dense.2.1 (hi i)) b.2
  refine ⟨n,fun y a => (mem_code _ _ _ _ _).mpr ?_⟩
  rw [asN_v]
  exact ⟨i.ok,u _ y.property a⟩

def image (M : Model.{u}) (Y d c : M.obj) :=
  Chart.part M (IU882.C M) fun r => ∃ x, M.mem x Y ∧ r = code M d c x

theorem vImage {Y d c : Γ → M.obj} (v : V A Y) (b : V A d) (a : V A c) :
    V A (fun t => image M (Y t) (d t) (c t)) := by
  apply vPart (V.const _)
  apply D.ex
  exact ((V.last _).mem v.up.up.up).and ((V.last A.up).up.eq
    (codeV b.up.up.up a.up.up.up (V.last _)))

theorem image_iff (Y d c r : M.obj) :
    M.mem r (image M Y d c) ↔ ∃ x, M.mem x Y ∧ r = code M d c x := by
  unfold image
  rw [Chart.part_spec (by apply D.ex; exact ((V.last _).mem (V.const _)).and ((V.root M).up.eq (codeV (V.const _) (V.const _) (V.last _))))]
  exact ⟨And.right,fun h => ⟨by obtain ⟨x,_,rfl⟩ := h;exact (M.power_spec _ _).mpr (code_real _ _ _ _),h⟩⟩

theorem image_native (p : Polish M Y d c R) : Native M (image M Y d c) := by
  apply real_native
  · intro r h
    obtain ⟨x,_,rfl⟩ := (image_iff _ _ _ _).mp h
    exact (M.power_spec _ _).mpr (code_real _ _ _ _)
  intro S σ
  obtain ⟨U,h,l⟩ := image_borel p S σ
  exact ⟨U,h,fun r => (l r).trans (image_iff _ _ _ _).symm⟩

def coded (M : Model.{u}) (Y d c E : M.obj) :=
  Chart.part M (image M Y d c) fun z => M.mem (point M Y d c z) E

theorem coded_spec (Y d c E z : M.obj) :
    M.mem z (coded M Y d c E) ↔ M.mem z (image M Y d c) ∧ M.mem (point M Y d c z) E :=
  Chart.part_spec ((pointV (V.const _) (V.const _) (V.const _) (V.root M)).mem (V.const _)) _

theorem coded_native (p : Polish M Y d c R) (a : Event (space M Y d) E) :
    Native M (coded M Y d c E) := by
  have v : DefMap M (point M Y d c) := fun z => pointV (V.const _) (V.const _) (V.const _) z
  have k := range_test (identity_stream M) d c R
  have h : Test (reals M) (fun z => RangeTest M d c R z ∧ M.mem (point M Y d c z) E) := by
    apply pull (B:=space M Y d) k v _ _ E a.2
    · exact fun x hx => ⟨⟨_,(point_spec p x.sub hx).1⟩,rfl⟩
    intro U _ op
    apply test_of_borel (k.1.and ((v (V.root M)).mem (V.const U)))
    have o : OpenIn M Y d U := by
      intro x m u
      obtain ⟨n,w⟩ := op ⟨x,m⟩ u
      exact ⟨n,fun y b => w ⟨y,b⟩⟩
    intro S σ
    obtain ⟨H,l,e⟩ := inverse_open p o S σ
    refine ⟨H,l,fun r => (e r).trans ?_⟩
    constructor
    · rintro ⟨x,m,g,t⟩
      refine ⟨(range_iff p r).mpr ⟨x,m,g⟩,?_⟩
      change M.mem (point M Y d c r.v) U
      rwa [g,point_code p m]
    · rintro ⟨m,t⟩
      have f := point_spec p r.sub m
      exact ⟨_,f.1,f.2,t⟩
  apply real_native (fun _ m => native_event (image_native p) _ ((coded_spec _ _ _ _ _).mp m).1)
  intro S σ
  obtain ⟨H,l,e⟩ := h.borel S σ
  refine ⟨H,l,fun r => (e r).trans ?_⟩
  exact (and_congr_left' ((range_iff p r).trans (image_iff _ _ _ _).symm)).trans
    (coded_spec _ _ _ _ _).symm

def lifted (M : Model.{u}) (Y d c μ : M.obj) :=
  push M Y (ActualBorel M) μ (code M d c)

theorem lifted_read (Y d c μ : M.obj) (e : Native M E) :
    read M (lifted M Y d c μ) E = read M μ (back M Y (code M d c) E) :=
  (push_spec (f:=code M d c) (fun v => codeV (V.const _) (V.const _) v) Y _ μ).2 E e

theorem lifted_law (p : Polish M Y d c R) (m : ChartLaw (space M Y d) μ) :
    BorelProbability M (lifted M Y d c μ) := by
  have s := code_stream p
  exact native_law.mp (push_law m (borel_empty M) (actualBorel_sigma M).2.1 s.defn
    (fun _ _ => (M.power_spec _ _).mpr (code_real _ _ _ _)) (fun _ => stream_native s))

theorem lifted_image (p : Polish M Y d c R) (m : ChartLaw (space M Y d) μ) :
    read M (lifted M Y d c μ) (image M Y d c) = CutOne M := by
  have e : back M Y (code M d c) (image M Y d c) = Y := by
    apply M.ext
    intro x
    rw [back_spec (code_stream p).defn,image_iff]
    exact ⟨And.left,fun h => ⟨h,x,h,rfl⟩⟩
  rw [lifted_read _ _ _ _ (image_native p),e]
  exact m.one

theorem lifted_coded (p : Polish M Y d c R) (μ : M.obj) (a : Event (space M Y d) E) :
    read M (lifted M Y d c μ) (coded M Y d c E) = read M μ E := by
  have e : back M Y (code M d c) (coded M Y d c E) = E := by
    apply M.ext
    intro x
    rw [back_spec (code_stream p).defn,coded_spec,image_iff]
    exact ⟨fun h => by simpa only [point_code p h.1] using h.2.2,
      fun h => ⟨a.1 _ h,⟨x,a.1 _ h,rfl⟩,by rwa [point_code p (a.1 _ h)]⟩⟩
  rw [lifted_read _ _ _ _ (coded_native p a),e]

end IU8101.FO.Probability
