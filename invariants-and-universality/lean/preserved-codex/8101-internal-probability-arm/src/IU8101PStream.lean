import IU8101PLaw
import IU8101ArrayCode
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {B : Chart M} {f : M.obj → M.obj} {E : M.obj}

theorem event_cut {P : M.obj → Prop} (a : Test B P) : Event B (cut B P) :=
  ⟨cut_sub _ a.1,fun S s => ⟨_,a.2 S s,fun _ => Iff.rfl⟩⟩

theorem real_sigma (M : Model.{u}) : (reals M).Sigma (ActualBorel M) := by
  have d := actualBorel_sigma M
  constructor
  · exact fun _ a o => actualBorel_open ⟨a,o⟩
  · intro E a H h k
    have e : H = ClopenDiff M (IU882.C M) E := by
      apply M.ext
      intro x
      rw [clopenDiff_spec]
      by_cases m : M.mem x (IU882.C M)
      · obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp m
        exact (k r).trans (and_iff_right m).symm
      exact iff_of_false (fun z => m (h _ z)) (fun z => m z.1)
    rw [e]
    exact d.2.2.1 _ a.2
  · intro E H a b K h k
    have e : K = TapeMeet M E H := by
      apply M.ext
      intro x
      rw [tapeMeet_spec]
      by_cases m : M.mem x (IU882.C M)
      · obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp m
        exact k r
      exact iff_of_false (fun z => m (h _ z)) (fun z => m (a.1 _ z.1))
    rw [e]
    exact borel_meet a.2 b.2
  intro G g E a k
  let H := tab M M.omega (read M G)
  obtain ⟨h,w⟩ := tab_spec M.omega ((V.const G).rd (V.root M))
  have u : IU882.Maps M M.omega (ActualBorel M) H :=
    ⟨h,fun i l => by rw [w i l];exact (g ⟨i,l⟩).2⟩
  have e : E = RosterUnion M H := by
    apply M.ext
    intro x
    rw [rosterUnion_spec]
    by_cases m : M.mem x (IU882.C M)
    · obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp m
      apply (k r).trans
      rw [and_iff_right m]
      exact exists_congr fun i => by rw [w _ i.ok];rfl
    exact iff_of_false (fun z => m (a _ z)) (fun z => m z.1)
  rw [e]
  exact d.2.2.2 _ u

theorem real_native (e : M.sub E (IU882.C M)) (b : (reals M).Borel ((reals M).test E)) :
    Native M E := by
  obtain ⟨H,h,k⟩ := b _ (real_sigma M)
  have q : H = E := by
    apply M.ext
    intro x
    by_cases m : M.mem x (IU882.C M)
    · obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp m
      exact k r
    exact iff_of_false (fun z => m (h.1 _ z)) (fun z => m (e _ z))
  exact q ▸ h.2

theorem stream_cylinder (s : Stream B f) (n : N M) (r : Real M) :
    Test B (fun z => M.mem (f z) (TapeCylinder M n r)) := by
  have t : Test B (fun z => ∀ i : N M, i < n → (M.mem i.v r.v ↔ M.mem i.v (f z))) := by
    apply test_all
    · exact fun i z => (i.lt (Num.const n)).imp ((i.v.mem (V.const _)).iff (i.v.mem (s.defn z)))
    exact fun i => (test_const _ _).imp ((test_const _ _).iff (s.bits i))
  apply t.on_chart ((s.defn (V.root M)).mem (V.const _))
  intro x
  let y : Real M := ⟨_,s.sub x⟩
  change _ ↔ M.mem y.v _
  rw [tapeCylinder_spec,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨y,rfl⟩)]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  change (M.mem i.v r.v ↔ M.mem i.v y.v) ↔ bit r i = bit y i
  exact ⟨fun e => by unfold bit; simp only [e],fun e => by rw [←IU821FO.bit_one,←IU821FO.bit_one,e]⟩

theorem stream_native (s : Stream B f) (e : Native M E) :
    Event B (back M B.box f E) := by
  have v : Internal M f := s.defn
  have d (U) := (s.defn (V.root M)).mem (V.const U)
  refine ⟨cut_sub B (d E),fun S σ => ?_⟩
  obtain ⟨T,k⟩ := sep (M.power (IU882.C M))
    ((backV v B.box (V.root M)).mem (V.const S))
  have g : ModelSigma M T := by
    refine ⟨fun _ h => ((k _).mp h).1,(k _).mpr ⟨(M.power_spec _ _).mpr (fun _ h => h),?_⟩,?_,?_⟩
    · apply σ.opens _ (cut_sub B (d _))
      exact fun _ _ => ⟨0,fun y _ => (cut_iff B (d _) y).mpr ((M.power_spec _ _).mpr (s.sub y))⟩
    · intro U u
      apply (k _).mpr
      refine ⟨(M.power_spec _ _).mpr (fun _ h => ((clopenDiff_spec _ _ _).mp h).1),?_⟩
      apply σ.negate _ ⟨cut_sub B (d U),((k _).mp u).2⟩ _ (cut_sub B (d _))
      intro x
      exact (cut_iff B (d _) x).trans ((clopenDiff_spec _ _ _).trans
        ((and_iff_right ((M.power_spec _ _).mpr (s.sub x))).trans (not_congr (cut_iff B (d _) x).symm)))
    intro G u
    apply (k _).mpr
    refine ⟨(M.power_spec _ _).mpr (fun _ h => ((rosterUnion_spec _ _).mp h).1),?_⟩
    let J := tab M M.omega (fun i => back M B.box f (read M G i))
    obtain ⟨_,j⟩ := tab_spec M.omega (backV v B.box ((V.const G).rd (V.root M)))
    apply σ.union J _ _ (cut_sub B (d _))
    · intro x
      apply (cut_iff B (d _) x).trans
      rw [rosterUnion_spec,and_iff_right (show M.mem (f (B.addr x)) (IU882.C M) from (M.power_spec _ _).mpr (s.sub x))]
      exact exists_congr fun i => by rw [j _ i.ok]; exact (cut_iff B (d _) x).symm
    intro i
    rw [j _ i.ok]
    exact ⟨cut_sub B (d _),((k _).mp (u.2 _ i.ok)).2⟩
  have l := (actualBorel_cyl_iff _).mp e T g (fun n x => (k _).mpr
    ⟨(M.power_spec _ _).mpr (native_event (native_borel_cylinder n x)),((stream_cylinder s n x).2 S σ).2⟩)
  exact ⟨_,⟨cut_sub B (d E),((k _).mp l).2⟩,fun _ => Iff.rfl⟩

end IU8101.FO.Probability
