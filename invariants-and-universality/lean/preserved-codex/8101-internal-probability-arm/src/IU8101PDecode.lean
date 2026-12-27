import IU8101PPi
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I U μ : M.obj}

def piEvents (M : Model.{u}) (X Dm I : M.obj) :=
  Chart.part M (M.power (Part M X I)) fun E => (piChart M X Dm I).Borel ((piChart M X Dm I).test E)

theorem piEvents_spec (X Dm I E : M.obj) :
    M.mem E (piEvents M X Dm I) ↔ Event (piChart M X Dm I) E := by
  have d := piBorelD X Dm (P:=fun z x => M.mem x z) (V.const I : V (base M) _)
    ((V.last _).mem (V.root M).up.up.up)
  unfold piEvents
  exact (Chart.part_spec (B:=M.power (Part M X I)) d E).trans (and_congr_left' (M.power_spec _ _))

theorem open_event {B : Chart M} (h : M.sub U B.box) (o : B.IsOpen (B.test U)) : Event B U :=
  ⟨h,fun _ σ => ⟨U,⟨h,σ.opens U h o⟩,fun _ => Iff.rfl⟩⟩

theorem pi_inverse {B : Chart M} {f : M.obj → M.obj} (s : Stream B f)
    (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (b : (piChart M X Dm I).Borel ((piChart M X Dm I).test U)) :
    Test B (fun z => ArrayTest M Dm C R I (f z) ∧ M.mem (unpack M X Dm C I (f z)) U) := by
  have v : DefMap M (fun z => unpack M X Dm C I (f z)) :=
    fun k => unpackV _ _ _ _ (s.defn k)
  have j := array_test s Dm C R I
  apply pull j v _ _ U b
  · intro x h
    exact ⟨⟨_,(array_spec p a (s.sub x) h).1⟩,rfl⟩
  intro E _ o
  have r : Test B (fun z => ∃ k : N M, piContained M X Dm C I E k ∧ piBoxBits M I (f z) k) :=
    test_ex (fun i t => (picontained_d X Dm C I E i).and (pibox_d I (s.defn t) i))
      (fun k => (test_const _ _).and (pibox_test s I k))
  apply (j.and r).on_chart (j.1.and ((v (V.root M)).mem (V.const _)))
  intro x
  apply and_congr_right
  intro h
  obtain ⟨hx,e⟩ := array_spec p a (s.sub x) h
  have w := pibox_neighborhood p o hx
  rw [e] at w
  exact w.symm

theorem packed_test (p : Codes M X Dm C R) {x : M.obj} (h : M.mem x (Part M X I)) :
    ArrayTest M Dm C R I (pack M Dm C I x) := by
  refine ⟨pack_padded _ _ _ _ _,fun i hi => ?_⟩
  rw [slice_pack _ _ _ _ _ hi]
  exact (range_iff (p.atCoord i) ⟨_,code_real _ _ _ _⟩).mpr ⟨_,((mem_part _ _ _ _).mp h).2 _ hi,rfl⟩

def projection (M : Model.{u}) (X Dm C I z : M.obj) :=
  rest M I (unpack M X Dm C M.omega z)

theorem proj_internal (X Dm C I : M.obj) : Internal M (projection M X Dm C I) :=
  fun v => restV (V.const _) (unpackV _ _ _ _ v)

theorem proj_mem (p : Codes M X Dm C R) (a : M.sub I M.omega)
    {z : M.obj} (h : M.mem z (supported M X Dm C)) :
    M.mem (projection M X Dm C I z) (Part M X I) :=
  rest_mem a (support_decode p h).1

theorem proj_native (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (e : Event (piChart M X Dm I) U) :
    Native M (back M (supported M X Dm C) (projection M X Dm C I) U) := by
  let H := back M (Part M X M.omega) (rest M I) U
  let r := restrictMap X Dm a
  have b : (piChart M X Dm M.omega).Borel ((piChart M X Dm M.omega).test H) := by
    intro S σ
    obtain ⟨E,h,u⟩ := r.preimage e.2 S σ
    refine ⟨E,h,fun x => (u x).trans ?_⟩
    change M.mem (rest M I x.val) U ↔ M.mem x.val H
    exact ((back_spec (f:=rest M I) r.defn _ U x.val).trans (and_iff_right x.property)).symm
  have t := pi_inverse (identity_stream M) p (fun _ g => g) b
  have f : Internal M (projection M X Dm C I) := proj_internal X Dm C I
  apply real_native (fun _ m => ((supported_spec _ _ _ _).mp ((back_spec f _ _ _).mp m).1).1)
  intro S σ
  obtain ⟨E,h,u⟩ := t.borel S σ
  refine ⟨E,h,fun x => (u x).trans ?_⟩
  apply Iff.trans _ (back_spec f _ _ _).symm
  constructor
  · rintro ⟨j,l⟩
    obtain ⟨k,g⟩ := array_spec p (fun _ w => w) x.sub j
    exact ⟨(support_range p _).mpr ⟨_,k,g⟩,((back_spec (f:=rest M I) r.defn _ _ _).mp l).2⟩
  rintro ⟨k,l⟩
  obtain ⟨v,g⟩ := support_decode p k
  have y := packed_test p v
  rw [g] at y
  exact ⟨y,(back_spec (f:=rest M I) r.defn _ _ _).mpr ⟨v,l⟩⟩

def arrayLaw (M : Model.{u}) (X Dm C μ I : M.obj) :=
  push M (supported M X Dm C) (piEvents M X Dm I) (joint M (bank M X Dm C μ)) (projection M X Dm C I)

theorem array_read (C μ : M.obj) (e : Event (piChart M X Dm I) U) :
    read M (arrayLaw M X Dm C μ I) U = read M (joint M (bank M X Dm C μ))
      (back M (supported M X Dm C) (projection M X Dm C I) U) :=
  (push_spec (proj_internal _ _ _ _) _ _ _).2 _ ((piEvents_spec _ _ _ _).mpr e)

theorem array_probability (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : M.sub I M.omega) : ChartLaw (piChart M X Dm I) (arrayLaw M X Dm C μ I) := by
  have m := native_law.mpr ((bank_rows p s).law ad)
  have l : Law M (supported M X Dm C) (Native M) (joint M (bank M X Dm C μ)) :=
    ⟨m.graph,m.cuts,m.empty,(support_full ad p s).2,m.sum⟩
  have eq : Event (piChart M X Dm I) = (fun E => M.mem E (piEvents M X Dm I)) :=
    funext fun E => propext (piEvents_spec _ _ _ E).symm
  unfold ChartLaw
  rw [eq]
  apply push_law l _ _ (proj_internal _ _ _ _) (fun _ => proj_mem p a)
    (fun _ h => proj_native p a ((piEvents_spec _ _ _ _).mp h))
  · exact (piEvents_spec _ _ _ _).mpr (open_event (fun _ h => (M.empty_spec _ h).elim)
      (fun _ b => (M.empty_spec _ b).elim))
  exact (piEvents_spec _ _ _ _).mpr (open_event (fun _ h => h) (fun _ _ => ⟨0,fun y _ => y.property⟩))

end IU8101.FO.Probability
