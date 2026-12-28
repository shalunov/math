import IU13BNativeMSLiftLevySequence
import IU13BNativeMSLabelMeasure
import IU13BNativeMSLiftComparison

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Large
variable {M E : ZFCModel.{0}}

/-- The literal lift of one old support measure. No assumption that a
receiving subset of the checked support is an old set. -/
def NativeSupportLift (e : Inclusion M E) (X μ : M.obj) (μ' : E.obj) : Prop :=
  ∀ S, E.mem S μ' ↔ E.sub S (e.j X) ∧ ∃ D, M.mem D μ ∧ E.sub (e.j D) S

theorem native_support_lift_object (e : Inclusion M E) (X μ : M.obj) :
    ∃ μ', NativeSupportLift e X μ μ' := by
  obtain ⟨μ',h⟩ := E.cut (E.power (e.j X)) (E.env (e.j μ))
    (fun s => ∃ D, E.mem D (s 1) ∧ E.sub D (s 0)) (by sets16410)
  refine ⟨μ',fun S => ?_⟩
  rw [h,E.laws.power_spec]
  change (_ ∧ ∃ D, E.mem D (e.j μ) ∧ E.sub D S) ↔ _
  exact and_congr_right fun _ => ⟨fun ⟨D,dm,ds⟩ => by
    obtain ⟨U,u,rfl⟩ := (e.members _ _).mp dm
    exact ⟨U,u,ds⟩,
    fun ⟨U,u,ds⟩ => ⟨e.j U,(e.mem _ _).mpr u,ds⟩⟩

/-- Pushforward on a genuine old label map commutes with support lift
even on arbitrary newly added receiving subsets. All witnesses used
in the two directions are the literal old preimage and old image. -/
theorem native_support_lift_pushforward (e : Inclusion M E)
    {X Y μ ν p : M.obj} {μ' ν' : E.obj} (pm : M.Map p X Y)
    (measure : MeasuresBy M X Y μ ν p)
    (fil : PowerFilter M X μ) (scope : ∀ B, M.mem B μ → M.sub B X)
    (src : NativeSupportLift e X μ μ') (dst : NativeSupportLift e Y ν ν') :
    MeasuresBy E (e.j X) (e.j Y) μ' ν' (e.j p) := by
  intro D C dY c
  constructor
  · intro cm
    obtain ⟨_,B,bm,bc⟩ := (src C).mp cm
    obtain ⟨R,r⟩ := M.cut Y (push B (M.env p))
      (fun s => ∃ a, M.mem a (s 1) ∧ M.atPair (s 2) a (s 0)) (by sets16410)
    change ∀ y, M.mem y R ↔ M.mem y Y ∧ ∃ a, M.mem a B ∧ M.atPair p a y at r
    have rY : M.sub R Y := fun y yr => ((r y).mp yr).1
    obtain ⟨T,t⟩ := pull_rows X p R
    have TB : M.sub B T := by
      intro a ba
      have ax := scope _ bm _ ba
      obtain ⟨ay,ap⟩ := pm.2 _ ax
      exact (t a).mpr ⟨ax,_,ap,(r _).mpr ⟨ay,a,ba,ap⟩⟩
    have Tμ := fil.2.2 _ _ bm TB (fun a av => ((t a).mp av).1)
    have Rν := (measure R T rY t).mp Tμ
    refine (dst D).mpr ⟨dY,R,Rν,?_⟩
    intro y yR
    obtain ⟨y₀,yr,rfl⟩ := (e.members _ _).mp yR
    obtain ⟨_,a,ab,ay⟩ := (r y₀).mp yr
    have ax := scope _ bm _ ab
    obtain ⟨ex,z,az,zd⟩ := (c (e.j a)).mp (bc _ ((e.mem _ _).mpr ab))
    have f := map_image e pm
    have eq := (map_at f az).symm.trans (map_at f ((e.graph _ _ _).mpr ay))
    exact eq ▸ zd
  · intro dν
    obtain ⟨_,R,r,rd⟩ := (dst D).mp dν
    have rY : M.sub R Y := fun y yr =>
      (e.mem _ _).mp (dY _ (rd _ ((e.mem _ _).mpr yr)))
    obtain ⟨B,b⟩ := pull_rows X p R
    have bμ := (measure R B rY b).mpr r
    refine (src C).mpr ⟨fun a ac => ((c a).mp ac).1,B,bμ,?_⟩
    intro a ab
    obtain ⟨a₀,aB,rfl⟩ := (e.members _ _).mp ab
    obtain ⟨aX,y,ay,yr⟩ := (b a₀).mp aB
    exact (c _).mpr ⟨(e.mem _ _).mpr aX,e.j y,(e.graph _ _ _).mpr ay,
      rd _ ((e.mem _ _).mpr yr)⟩

/-- Construct, rather than assume, the single target lift; it is the
receiving pushforward on every new subset of the checked label stock. -/
theorem native_lifted_label_measure_actual (e : Inclusion M E)
    {X Y μ ν p : M.obj} {μ' : E.obj} (pm : M.Map p X Y)
    (measure : MeasuresBy M X Y μ ν p)
    (fil : PowerFilter M X μ) (scope : ∀ B, M.mem B μ → M.sub B X)
    (src : NativeSupportLift e X μ μ') :
    ∃ ν', NativeSupportLift e Y ν ν' ∧
      MeasuresBy E (e.j X) (e.j Y) μ' ν' (e.j p) := by
  obtain ⟨ν',h⟩ := native_support_lift_object e Y ν
  exact ⟨ν',h,native_support_lift_pushforward e pm measure fil scope src h⟩

end IU13B1.Large
