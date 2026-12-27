import IU881FixedSurvivor
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc mul_one one_mul
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
open IU821FO (Level InCyl Cyl cyl_eq own agreeCyl pow size slice Region Local OpenAt)
open IU863.Labels
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5100
variable {G B μ E X Y Z F L R T : M.obj} {p x z : Real M} {a n w k h l b : N M} {U : Real M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M)
open Masking Vote

def rawLabel (x : Real M) := Masking.mark x (observes d (left x)) (tagOf d (left x))

theorem labels_set :
    ∃ W, ∀ x r j, At W x r j ↔ r = observes d (left x) ∧ j = tagOf d (left x) := by
  let P := fun z => ∃ x, z = rawLabel d x
  have u : D (base M) P := by
    apply D.exR
    have v := RV.view (V.last (base M))
    have w := leftD v
    exact (V.root M).up.eq ((v.v.ord (observationV d.G d.B w).v).ord (tagOfV d w).v)
  obtain ⟨W,s⟩ := sep (cross M (twoTapes M) M.omega) u
  refine ⟨W,fun x r j => ?_⟩
  have c : M.mem (Masking.mark x r j) (cross M (twoTapes M) M.omega) :=
    in_cross (in_cross ((M.power_spec _ _).mpr x.sub) ((M.power_spec _ _).mpr r.sub)) j.ok
  rw [At,s,and_iff_right c]
  constructor
  · rintro ⟨y,b⟩
    obtain ⟨v,i⟩ := op_inj (M:=M) b
    obtain ⟨l,t⟩ := op_inj (M:=M) v
    have a : x = y := Real.ext l
    subst y
    exact ⟨Real.ext t,N.ext i⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨x,rfl⟩

theorem table_run {W : M.obj} {T n : N M} {V : Real M}
    (a : ∀ x r j, At W x r j ↔ r = observes d (left x) ∧ j = tagOf d (left x))
    (g : ∀ x, OpenAt V 0 x ↔ OpenAt U 0 (left x))
    (t : ∀ x, ¬ OpenAt U 0 x → correctAt d roll h T n x) :
    Run W V 0 h T n := by
  intro x r j b l
  obtain ⟨rfl,rfl⟩ := (a _ _ _).mp l
  have v := t (left x) (fun q => b ((g x).mpr q))
  have y : bit (left x) 0 = bit x 0 := by rw [left_bit,ev0]
  refine ⟨(tag_leading d _).trans y,fun i p _ => ?_⟩
  obtain ⟨f,o,c,_⟩ := v.2 i p
  have e := sound_transition d v.1 f (coordinate_degree (roll_permutations i) _)
  refine ⟨observes d (roll i (left x)),(a _ _ _).mpr ?_,e,c.1⟩
  rw [Masking.move,left_join]
  exact ⟨rfl,o⟩

theorem survivor_decode {W : M.obj} {T n : N M} {V : Real M}
    (a : ∀ x r j, At W x r j ↔ r = observes d (left x) ∧ j = tagOf d (left x))
    (v : Run W V 0 (ev h) T n)
    (s : Always V 0 h (join x d.p) (mask (join x d.p))) :
    TLe d.p (join (observes d x) (observes d (shadow d.p x))) := by
  have b : At W (join x d.p) (observes d x) (tagOf d x) :=
    (a _ _ _).mpr (by rw [left_join]; exact ⟨rfl,rfl⟩)
  have c : At W (mask (join x d.p)) (observes d (shadow d.p x)) (tagOf d (shadow d.p x)) :=
    (a _ _ _).mpr (by rw [join_shadow,left_join]; exact ⟨rfl,rfl⟩)
  have p := Search.payload_computes (live_payload v (always_live s) b c)
  rwa [right_join] at p

theorem records_impossible (ad : AD M) (t : revealedSystem d) : False := by
  obtain ⟨U,T,n,e,q⟩ := finite_child_table d ad t (roll_list M)
    roll_permutations (ev (Walsh.half M)) (sixth M)
  obtain ⟨V,g⟩ := joined_window U
  obtain ⟨W,a⟩ := labels_set d
  have v := table_run d a g q
  obtain ⟨x,f⟩ := fixed_survivor d.m e g d.p
  obtain ⟨r,s⟩ := pair_domain f
  have p : soundInput d x := (q x (fun l => r ((g _).mpr (by rw [left_join]; exact l)))).1
  have b : soundInput d (shadow d.p x) :=
    (q _ (fun l => s ((g _).mpr (by rw [join_shadow,left_join]; exact l)))).1
  exact (shadow_pair d p b).2 (survivor_decode d a v f)
end IU881.Freeze.Block.Fourier
