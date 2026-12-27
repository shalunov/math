import IU8101PMarginal
import IU862NativeDegreeTestCore
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {μ E F G X Dm C R : M.obj}

theorem null_of_sub (m : BorelProbability M μ) (e : Native M E) (f : Native M F)
    (s : M.sub E F) (h : read M μ F = M.empty) : read M μ E = M.empty := by
  have a := probability_mono m e f s
  rw [h] at a
  exact M.ext _ _ fun z => ⟨a z,fun b => (M.empty_spec _ b).elim⟩

theorem null_roster (m : BorelProbability M μ) (g : IU882.Maps M M.omega (ActualBorel M) G)
    (h : ∀ i : N M, read M μ (read M G i.v) = M.empty) : read M μ (RosterUnion M G) = M.empty := by
  have a := disjointize_borel g
  rw [←disjointize_union,m.2.2.2 _ a (disjointize_disjoint (fun i => native_event (g.2 _ i.ok)))]
  apply countableCutSum_empty (probability_values_maps m a)
  intro i
  rw [values_read]
  apply null_of_sub m (a.2 _ i.ok) (g.2 _ i.ok) _ (h i)
  rw [disjointize_read]
  exact fun _ b => ((clopenDiff_spec _ _ _).mp b).1

theorem full_iff (m : BorelProbability M μ) (e : Native M E) :
    read M μ E = CutOne M ↔ read M μ (ClopenDiff M (IU882.C M) E) = M.empty := by
  have a := native_diff_add m (actualBorel_sigma M).2.1 e (native_event e)
  have d := (actualBorel_sigma M).2.2.1 _ e
  rw [m.2.2.1] at a
  constructor
  · intro h
    apply bounded_cancel (m.1.2 _ d) (numerical_zero M) (m.1.2 _ e)
      (probability_cut_bounded m d) (fun _ b => (M.empty_spec _ b).elim) (probability_cut_bounded m e)
    rw [←a,cutAdd_comm (numerical_zero M) (m.1.2 _ e),cut_add_zero (m.1.2 _ e),h]
  intro h
  rwa [h,cutAdd_comm (numerical_zero M) (m.1.2 _ e),cut_add_zero (m.1.2 _ e),eq_comm] at a

theorem meet_full (m : BorelProbability M μ) (e : Native M E) (f : Native M F)
    (h : read M μ F = CutOne M) : read M μ (TapeMeet M F E) = read M μ E := by
  have b := borel_meet f e
  have z := null_of_sub m (borel_diff_two e b) ((actualBorel_sigma M).2.2.1 _ f)
    (fun x hx => by
      obtain ⟨t,l⟩ := (clopenDiff_spec _ _ _).mp hx
      exact (clopenDiff_spec _ _ _).mpr ⟨native_event e _ t,fun a => l ((tapeMeet_spec _ _ _).mpr ⟨a,t⟩)⟩)
    ((full_iff m f).mp h)
  have a := native_diff_add m e b (fun _ k => ((tapeMeet_spec _ _ _).mp k).2)
  rwa [z,cutAdd_comm (numerical_zero M) (m.1.2 _ b),cut_add_zero (m.1.2 _ b),eq_comm] at a

def supported (M : Model.{u}) (X Dm C : M.obj) :=
  Chart.part M (IU882.C M) fun z => ∀ i : N M,
    M.mem (slice M z i) (image M (read M X i.v) (read M Dm i.v) (read M C i.v))

theorem supported_spec (X Dm C z : M.obj) :
    M.mem z (supported M X Dm C) ↔ M.mem z (IU882.C M) ∧ ∀ i : N M,
      M.mem (slice M z i) (image M (read M X i.v) (read M Dm i.v) (read M C i.v)) := by
  apply Chart.part_spec
  apply D.allN
  have i := Num.norm (V.last (base M))
  exact (sliceV (V.root M).up i).mem
    (vImage ((V.const X).rd i.v) ((V.const Dm).rd i.v) ((V.const C).rd i.v))

theorem support_full (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ) :
    Native M (supported M X Dm C) ∧
      read M (joint M (bank M X Dm C μ)) (supported M X Dm C) = CutOne M := by
  let B := fun i : N M => image M (read M X i.v) (read M Dm i.v) (read M C i.v)
  let H := fun i : N M => ClopenDiff M (IU882.C M) (rowTest M i (B i))
  let G := tab M M.omega fun x => H (asN M x)
  have t : On M M.omega G ∧ ∀ i : N M, read M G i.v = H i := by
    have r : V (base M) (fun x => H (asN M x)) := by
      have i := Num.norm (V.root M)
      exact vClopenDiff (V.const _) (vRowTest i
        (vImage ((V.const X).rd i.v) ((V.const Dm).rd i.v) ((V.const C).rd i.v)))
    have a := tab_spec M.omega r
    refine ⟨a.1,fun i => ?_⟩
    unfold G
    rw [a.2 _ i.ok,asN_v]
  obtain ⟨l,b,m,_⟩ := bank_product ad p s
  have a : IU882.Maps M M.omega (ActualBorel M) G := by
    refine ⟨t.1,fun i hi => ?_⟩
    rw [t.2 ⟨i,hi⟩]
    exact (actualBorel_sigma M).2.2.1 _ (rowTest_native _ (b _).1)
  have n := null_roster m a (by
    intro i
    rw [t.2 i]
    apply (full_iff m (rowTest_native i (b i).1)).mp
    rw [marginal ad l (b i).1]
    exact (b i).2.1)
  have e : supported M X Dm C = ClopenDiff M (IU882.C M) (RosterUnion M G) := by
    apply M.ext
    intro z
    rw [supported_spec,clopenDiff_spec,roster_joins a]
    apply and_congr_right
    intro hz
    simp only [t.2,H,clopenDiff_spec,rowTest_spec,hz,true_and,not_exists,not_not]
    rfl
  have g := (actualBorel_sigma M).2.2.2 _ a
  rw [e]
  refine ⟨(actualBorel_sigma M).2.2.1 _ g,?_⟩
  have r := native_diff_add m (actualBorel_sigma M).2.1 g (native_event g)
  rwa [m.2.2.1,n,cut_add_zero (m.1.2 _ ((actualBorel_sigma M).2.2.1 _ g)),eq_comm] at r

theorem support_decode (p : Codes M X Dm C R) {z : M.obj} (h : M.mem z (supported M X Dm C)) :
    M.mem (unpack M X Dm C M.omega z) (Part M X M.omega) ∧
    pack M Dm C M.omega (unpack M X Dm C M.omega z) = z := by
  obtain ⟨c,b⟩ := (supported_spec _ _ _ _).mp h
  apply array_spec p (fun _ k => k) ((M.power_spec _ _).mp c)
  refine ⟨fun k => by rw [cp_undo_internal,and_iff_right (lo k).ok],fun i _ => ?_⟩
  exact (range_iff (p.atCoord i) ⟨_,slice_sub M z i⟩).mpr ((image_iff _ _ _ _).mp (b i))

theorem support_range (p : Codes M X Dm C R) (z : M.obj) :
    M.mem z (supported M X Dm C) ↔ ∃ x, M.mem x (Part M X M.omega) ∧ pack M Dm C M.omega x = z := by
  refine ⟨fun h => ⟨_,support_decode p h⟩,?_⟩
  rintro ⟨x,h,rfl⟩
  refine (supported_spec _ _ _ _).mpr ⟨(IU882.C_spec _).mpr ⟨packed M _ _ _ _,rfl⟩,fun i => ?_⟩
  rw [slice_pack _ _ _ _ _ i.ok,image_iff]
  exact ⟨_,((mem_part _ _ _ _).mp h).2 _ i.ok,rfl⟩

end IU8101.FO.Probability
