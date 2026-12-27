import IU891TimedWords
import IU862BitGraph
import IU862NativeZF

/-! Identify the two presentations of the Borel generators on the
    same internal graph reals, for all model lengths. -/
open IU823FO (Model N S)
open IU.SmallTests
open IU822Internal IU822Internal.DiagProb
open IU862.Native.Bridge
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y n i j k l μ : M.obj}

theorem app_get : app f x y ↔ Get f x y := app_iff.trans get_iff.symm

theorem two_bit (v : M.obj) : M.mem v M.two ↔ IU822Internal.bit v := by
  rw [bit_iff]
  have e := ReverseZF.succ_spec M M.one v
  have z := ReverseZF.succ_spec M M.empty v
  exact e.trans (or_congr (z.trans (or_iff_right (M.empty_spec v))) Iff.rfl)

theorem binary_mem (hc : CantorSpace c M.omega) (v : M.obj) :
    M.mem v c ↔ IU822Internal.binary v := by
  rw [cantor_iff hc]
  constructor
  · exact fun h => ⟨M.omega,M.two,native_omega M,two_bit,graph_iff.mpr h⟩
  · rintro ⟨w,u,e,h,g⟩
    rw [omega_iff.mp e,M.ext u M.two (fun x => (h x).trans (two_bit x).symm)] at g
    exact graph_iff.mp g

theorem graph_cantor (M : Model.{u}) : CantorSpace (bits M) M.omega := by
  obtain ⟨c,hc⟩ := (zf M).cantor M.omega
  have eq := M.ext (bits M) c fun v => (bits_spec v).trans (binary_mem hc v).symm
  rwa [eq]

theorem seq_map : sequenceIn f s ↔ MapTo f M.omega s := by
  constructor
  · rintro ⟨w,e,h⟩
    rw [omega_iff.mp e] at h
    exact map_iff.mpr (graph_iff.mp h)
  · exact fun h => ⟨_,native_omega M,graph_iff.mpr (map_iff.mp h)⟩

theorem seq_union : unionOf f a ↔ SeqUnion a f M.omega := by
  unfold unionOf inUnion SeqUnion
  exact forall_congr' fun _ => iff_congr Iff.rfl (exists_congr fun _ =>
    exists_congr fun _ => and_congr nat_iff (and_congr app_get Iff.rfl))

theorem cyl_iff (hc : CantorSpace c M.omega) (_hn : M.mem n M.omega)
    (hr : IU881.Maps M M.omega M.two r) (ht : MapTo t n M.two) (u : Sub t r) :
    cylinder a r n ↔ Cylinder a t c := by
  have eq (v : M.obj) : IU822Internal.binary v ∧ agrees v r n ↔ M.mem v c ∧ Sub t v := by
    rw [← binary_mem hc v]
    apply and_congr_right
    intro hv
    rw [prefix_read ht hr u ((cantor_iff hc _).mp hv)]
    exact forall_congr' fun _ => imp_congr_right fun _ =>
      forall_congr' fun _ => iff_congr app_get app_get
  exact ⟨fun h v => (h v).trans (eq v),fun h v => (h v).trans (eq v).symm⟩

theorem as_cylinder (hc : CantorSpace c M.omega) (ht : Word t M.omega)
    (h : Cylinder a t c) : borel a := by
  obtain ⟨n,r,hn,e,hr,u⟩ := word_extends ht
  exact zf_borel_cylinder (native_zf M)
    ((binary_mem hc r).mp ((cantor_iff hc r).mpr hr))
    (nat_iff.mpr hn) ((cyl_iff hc hn hr e u).mpr h)

theorem family_base (hc : CantorSpace c M.omega) (hd : borelFamily d) :
    BaseSigma d c M.omega := by
  have z := native_zf M
  refine ⟨⟨?_,?_,?_,?_,?_⟩,fun _ _ ht e => (hd.2 _).mpr (as_cylinder hc ht e)⟩
  · exact fun _ h x hx => (binary_mem hc x).mpr (hd.1.1 _ h x hx)
  · exact (hd.2 _).mpr (zf_borel_full z (binary_mem hc))
  · intro A B hA e
    obtain ⟨B',hB,he⟩ := zf_borel_complement z ((hd.2 _).mp hA)
    have eq := M.ext B B' fun x => (e x).trans
      ((and_congr (binary_mem hc x) Iff.rfl).trans (he x).symm)
    rw [eq]
    exact (hd.2 _).mpr hB
  · intro A B T hA hB hT
    obtain ⟨U,bU,gU⟩ := IU822Internal.Fair.union_borel_exists z
      ((hd.2 _).mp hA) ((hd.2 _).mp hB)
    rw [M.ext T U (fun x => (hT x).trans (gU x).symm)]
    exact (hd.2 _).mpr bU
  · intro F B hF hB
    obtain ⟨U,bU,gU⟩ := hd.1.2.2.2 F (seq_map.mpr hF)
    rw [M.ext B U (fun x => (hB x).trans ((seq_union.mp gU) x).symm)]
    exact bU


theorem as_sigma (hc : CantorSpace c M.omega) (h : BaseSigma s c M.omega) :
    cylinderSigma s := by
  refine ⟨fun A ha v hv => (binary_mem hc v).mp (h.1.1 _ ha _ hv),?_,?_,?_⟩
  · intro u l hu hlen
    have g := (cantor_iff hc u).mp ((binary_mem hc u).mpr hu)
    have nl := nat_iff.mp hlen
    obtain ⟨w,hw,q⟩ := short_exists g nl
    obtain ⟨A,e,_⟩ := zf_cylinder (native_zf M) u l
    exact ⟨A,h.2 A w ⟨_,l,two_binary M,nl,hw⟩ ((cyl_iff hc nl g hw q).mp e),e⟩
  · intro A ha
    obtain ⟨B,e⟩ := IU823FO.sep c (p:=fun v => ¬M.mem v A) (by fd)
    exact ⟨B,h.1.2.2.1 _ _ ha e,fun v => (e v).trans (and_congr (binary_mem hc v) Iff.rfl)⟩
  · intro F hf
    have m := seq_map.mp hf
    obtain ⟨A,e⟩ := IU823FO.sep c (p:=fun v => ∃ j y,
      M.mem j M.omega ∧ M.mem (M.ordered j y) F ∧ M.mem v y) (by fd)
    have u : SeqUnion A F M.omega := by
      intro v
      refine (e v).trans ⟨?_,?_⟩
      · rintro ⟨_,j,y,hj,g,q⟩
        exact ⟨j,y,hj,get_iff.mpr g,q⟩
      · rintro ⟨j,y,hj,g,q⟩
        exact ⟨h.1.1 _ (m.range g) _ q,j,y,hj,get_iff.mp g,q⟩
    exact ⟨A,h.1.2.2.2.2 _ _ m u,seq_union.mpr u⟩

theorem borel_iff (hc : CantorSpace c M.omega) : borel a ↔ BorelSet a c M.omega := by
  constructor
  · intro h
    exact ⟨fun v hv => (binary_mem hc v).mpr (h.1 _ hv),
      fun _ s => h.2 _ (as_sigma hc s)⟩
  · intro h
    obtain ⟨D,e,_⟩ := zf_borelFamily (native_zf M)
    exact (e.2 a).mp (h.2 D (family_base hc e))

theorem borels (hc : CantorSpace c M.omega) (d₀ : borelFamily d) : Borels d c M.omega :=
  fun A => (d₀.2 A).trans (borel_iff hc)

end IU891.Timed
