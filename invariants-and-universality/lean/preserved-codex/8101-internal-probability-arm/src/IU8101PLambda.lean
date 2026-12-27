import IU8101PBank
import IU862NativePhysicalRectangleLaw
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {P : M.obj → Prop}

/-- Cylinder generation with internally definable membership and internal rosters. -/
theorem by_cylinders (d : ∀ {Δ : Type u} {W : Ctx M Δ} {g : Δ → M.obj}, V W g → D W (fun t => P (g t))) (z : P M.empty)
    (cy : ∀ n : N M, ∀ r : Real M, P (TapeCylinder M n r))
    (di : ∀ X Y, Native M X → Native M Y → M.sub Y X → P X → P Y → P (ClopenDiff M X Y))
    (un : ∀ G, IU882.Maps M M.omega (ActualBorel M) G → DisjointRoster M G →
      (∀ i : N M, P (read M G i.v)) → P (RosterUnion M G))
    (E : M.obj) (e : Native M E) : P E := by
  have w : D (base M) (fun X => ∀ n : N M, ∀ r : Real M, P (TapeMeet M (TapeCylinder M n r) X)) := by
    apply D.allN
    apply D.allR
    have v := vTapeMeet (rvTapeCylinder (Num.norm (V.last (base M))).up
      (RV.view (V.last (base M).up))) (V.root M).up.up
    exact d v
  obtain ⟨B,b⟩ := sep (ActualBorel M) w
  have sub : M.sub B (ActualBorel M) := fun _ h => ((b _).mp h).1
  have top : M.mem (IU882.C M) B := (b _).mpr ⟨(actualBorel_sigma M).2.1,
    fun n r => by rw [meet_top (native_borel_cylinder n r)]; exact cy n r⟩
  have diff (X Y) (x : M.mem X B) (y : M.mem Y B) (s : M.sub Y X) :
      M.mem (ClopenDiff M X Y) B := by
    refine (b _).mpr ⟨borel_diff_two (sub _ x) (sub _ y),fun n r => ?_⟩
    rw [meet_diff]
    have c := native_borel_cylinder n r
    exact di _ _ (borel_meet c (sub _ x)) (borel_meet c (sub _ y))
      (fun t h => (tapeMeet_spec _ _ _).mpr (((tapeMeet_spec _ _ _).mp h).imp_right (s t)))
      (((b _).mp x).2 n r) (((b _).mp y).2 n r)
  have union (G) (g : IU882.Maps M M.omega B G) (a : DisjointRoster M G) :
      M.mem (RosterUnion M G) B := by
    have t : IU882.Maps M M.omega (ActualBorel M) G :=
      ⟨g.1,fun i h => sub _ (g.2 i h)⟩
    refine (b _).mpr ⟨(actualBorel_sigma M).2.2.2 _ t,fun n r => ?_⟩
    obtain ⟨H,h,k,u,v⟩ := meet_disjoint_union a (TapeCylinder M n r)
    rw [←v]
    apply un _ ⟨h,?_⟩ k
    · intro i
      rw [u]
      exact ((b _).mp (g.2 _ i.ok)).2 n r
    intro i hi
    let j : N M := ⟨i,hi⟩
    change M.mem (read M H j.v) _
    rw [u]
    exact borel_meet (native_borel_cylinder _ _) (t.2 i hi)
  have cyl (n : N M) (r : Real M) : Preserves M B (TapeCylinder M n r) := by
    intro X h
    refine (b _).mpr ⟨borel_meet (sub _ h) (native_borel_cylinder _ _),fun k s => ?_⟩
    rw [meet_sym X,←meet_assoc]
    have j := ((b _).mp h).2
    rcases total k n with l|l
    · rcases meet_cylinder_sub l s r with a|a
      · rw [a,meet_empty_left];exact z
      · rw [a];exact j n r
    rw [meet_sym (TapeCylinder M k s)]
    rcases meet_cylinder_sub (.inr l) r s with a|a
    · rw [a,meet_empty_left];exact z
    rw [a];exact j k s
  have h := sigma_preserves sub diff union cyl E e _ top
  rw [meet_sym,meet_top e] at h
  have a := ((b E).mp h).2 0 (view M M.empty)
  rwa [tapeCylinder_zero,meet_sym,meet_top e] at a

end IU8101.FO.Probability
