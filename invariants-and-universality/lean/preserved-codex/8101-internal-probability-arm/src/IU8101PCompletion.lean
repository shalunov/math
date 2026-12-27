import IU8101PIndependent
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I μ ν E F : M.obj}

def Completed (M : Model.{u}) (Y : M.obj) (D : M.obj → Prop) (μ E c : M.obj) :=
  M.sub E Y ∧ ∃ A Z, D A ∧ D Z ∧ read M μ Z = M.empty ∧ read M μ A = c ∧
    ∀ x, ¬ M.mem x Z → (M.mem x E ↔ M.mem x A)

def CompletedEvent (B : Chart M) (μ E c : M.obj) := Completed M B.box (Event B) μ E c

theorem pi_null_sub (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm I) ν) (e : Event (piChart M X Dm I) E)
    (f : Event (piChart M X Dm I) F) (sub : M.sub E F) (h : read M ν F = M.empty) :
    read M ν E = M.empty := by
  have t := pi_diff p a m f e sub
  rw [h] at t
  have k : Event (piChart M X Dm I) (ClopenDiff M F E) := by
    have b : Test (piChart M X Dm I) (fun x => M.mem x F ∧ ¬ M.mem x E) :=
      (test_of_borel ((V.root M).mem (V.const F)) f.2).and
        (test_of_borel ((V.root M).mem (V.const E)) e.2).neg
    refine ⟨fun _ u => f.1 _ ((clopenDiff_spec _ _ _).mp u).1,?_⟩
    exact (b.congr (fun x => (clopenDiff_spec F E x).symm)).borel
  rw [cutAdd_comm (m.cuts _ k) (m.cuts _ e)] at t
  have d := cut_add_increasing (m.cuts _ e) (m.cuts _ k)
  rw [←t] at d
  exact M.ext _ _ fun x => ⟨d x,fun g => (M.empty_spec _ g).elim⟩

theorem diff_event {B : Chart M} (e : Event B E) (f : Event B F) : Event B (ClopenDiff M E F) := by
  have t : Test B (fun x => M.mem x E ∧ ¬ M.mem x F) :=
    (test_of_borel ((V.root M).mem (V.const E)) e.2).and
      (test_of_borel ((V.root M).mem (V.const F)) f.2).neg
  exact ⟨fun _ u => e.1 _ ((clopenDiff_spec _ _ _).mp u).1,
    (t.congr (fun x => (clopenDiff_spec E F x).symm)).borel⟩

theorem drop_null (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm I) ν) (e : Event (piChart M X Dm I) E)
    (f : Event (piChart M X Dm I) F) (h : read M ν F = M.empty) :
    read M ν (ClopenDiff M E F) = read M ν E := by
  have t := event_meet e f
  have b := pi_null_sub p a m t f (fun _ u => ((tapeMeet_spec _ _ _).mp u).2) h
  have r := pi_diff p a m e t (fun _ u => ((tapeMeet_spec _ _ _).mp u).1)
  have l : ClopenDiff M E (TapeMeet M E F) = ClopenDiff M E F := M.ext _ _ fun x => by
    simp only [clopenDiff_spec,tapeMeet_spec]
    tauto
  rwa [l,b,cut_add_zero (m.cuts _ (diff_event e f)),eq_comm] at r

theorem completed_unique {b c : M.obj} (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm I) ν)
    (r : CompletedEvent (piChart M X Dm I) ν E b)
    (s : CompletedEvent (piChart M X Dm I) ν E c) : b = c := by
  obtain ⟨_,A,T,e,t,h,rfl,u⟩ := r
  obtain ⟨_,B,Z,f,z,k,rfl,w⟩ := s
  have y : ClopenDiff M (ClopenDiff M A T) Z = ClopenDiff M (ClopenDiff M B Z) T := by
    apply M.ext
    intro x
    simp only [clopenDiff_spec]
    exact ⟨fun ⟨⟨d,l⟩,i⟩ => ⟨⟨(w x i).mp ((u x l).mpr d),i⟩,l⟩,
      fun ⟨⟨d,i⟩,l⟩ => ⟨⟨(u x l).mp ((w x i).mpr d),l⟩,i⟩⟩
  rw [←drop_null p a m e t h,←drop_null p a m (diff_event e t) z k,y,
    drop_null p a m (diff_event f z) t h,drop_null p a m f z k]

theorem completed_back {Y W Z c : M.obj} {D T : M.obj → Prop} {f : M.obj → M.obj}
    (v : Internal M f) (b : M.sub W Z)
    (l : ∀ U, D U → T (back M W f U) ∧ read M μ (back M W f U) = read M ν U)
    (e : Completed M Y D ν E c) : Completed M Z T μ (back M W f E) c := by
  obtain ⟨_,A,N,h,k,n,r,u⟩ := e
  refine ⟨fun _ m => b _ ((back_spec v _ _ _).mp m).1,_,_,(l A h).1,(l N k).1,
    (l N k).2.trans n,(l A h).2.trans r,?_⟩
  intro x g
  rw [back_spec v,back_spec v]
  exact and_congr_right fun hx => u _ (fun t => g ((back_spec v _ _ _).mpr ⟨hx,t⟩))

theorem completion_projection {c : M.obj} (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (a : M.sub I M.omega) (m : ProductLaw M X Dm μ I ν)
    (e : CompletedEvent (piChart M X Dm I) ν E c) :
    Completed M (IU882.C M) (Native M) (joint M (bank M X Dm C μ))
      (back M (supported M X Dm C) (projection M X Dm C I) E) c := by
  apply completed_back (proj_internal _ _ _ _) (native_event (support_full ad p s).1) _ e
  intro U h
  exact ⟨proj_native p a h,by rw [product_unique p a m (product_law ad p s a),array_read C μ h]⟩

theorem packed_joint (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) (e : Native M E) :
    read M ν (back M (Part M X M.omega) (pack M Dm C M.omega) E) =
      read M (joint M (bank M X Dm C μ)) E := by
  have a : M.sub M.omega M.omega := fun _ h => h
  have v : Internal M (pack M Dm C M.omega) := (pi_stream p M.omega).defn
  have h := support_full ad p s
  have q : back M (supported M X Dm C) (projection M X Dm C M.omega)
      (back M (Part M X M.omega) (pack M Dm C M.omega) E) = TapeMeet M (supported M X Dm C) E := by
    apply M.ext
    intro z
    rw [back_spec (proj_internal _ _ _ _),back_spec v,tapeMeet_spec]
    apply and_congr_right
    intro u
    obtain ⟨w,r⟩ := support_decode p u
    have l : projection M X Dm C M.omega z = unpack M X Dm C M.omega z :=
      On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp w).1 (rest_spec _ _ _).2
    rw [l,and_iff_right w,r]
  have d : Event (piChart M X Dm M.omega) (back M (Part M X M.omega) (pack M Dm C M.omega) E) := stream_native (pi_stream p M.omega) e
  rw [product_unique p a m (product_law ad p s a),array_read C μ d,
    q,meet_full ((bank_rows p s).law ad) e h.1 h.2]

theorem completion_transport {c : M.obj} (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) (b : M.sub E (Part M X M.omega)) :
    CompletedEvent (piChart M X Dm M.omega) ν E c ↔
    Completed M (IU882.C M) (Native M) (joint M (bank M X Dm C μ))
      (back M (supported M X Dm C) (projection M X Dm C M.omega) E) c := by
  have a : M.sub M.omega M.omega := fun _ h => h
  refine ⟨completion_projection ad p s a m,fun e => ?_⟩
  have v : Internal M (pack M Dm C M.omega) := (pi_stream p M.omega).defn
  have q : back M (Part M X M.omega) (pack M Dm C M.omega)
      (back M (supported M X Dm C) (projection M X Dm C M.omega) E) = E := by
    apply M.ext
    intro x
    rw [back_spec v,back_spec (proj_internal _ _ _ _)]
    by_cases hx : M.mem x (Part M X M.omega)
    · have r := (support_range p _).mpr ⟨x,hx,rfl⟩
      have l : rest M M.omega x = x :=
        On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hx).1 (rest_spec _ _ _).2
      rw [and_iff_right hx,and_iff_right r,projection,unpack_pack p a hx,l]
    exact iff_of_false (fun h => hx h.1) (fun h => hx (b _ h))
  have t := completed_back (T:=Event (piChart M X Dm M.omega)) (μ:=ν) (Z:=Part M X M.omega)
    (W:=Part M X M.omega) v (fun _ h => h)
    (fun _ u => ⟨stream_native (pi_stream p _) u,packed_joint ad p s m u⟩) e
  rwa [q] at t

end IU8101.FO.Probability
