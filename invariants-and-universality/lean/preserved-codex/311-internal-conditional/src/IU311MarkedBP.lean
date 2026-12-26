import IU311Actual
import IU311InternalCharacteristic

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {d u c f : M.obj}

theorem chart_marked_bp (ad : AD M) (hc : Chart M d u c) : MarkedBP M d u := by
  intro R hr
  let S := cut M (Boards M d) R
  let P (a : M.obj) := ∃ x, Fits M d u x ∧ read M c x = a ∧ M.mem x S
  have hp₀ (T : M.obj) : D (base M)
      (fun a => ∃ x, Fits M d u x ∧ read M c x = a ∧ M.mem x T) := by
    apply D.ex
    apply D.and (dFits (V.const _) (V.const _) (V.last _))
    obj311
  have hp : D (base M) P := hp₀ S
  let A := cut M (Cantor M) P
  have repr (x : M.obj) (hx : Fits M d u x) : M.mem (read M c x) A ↔ R x := by
    change M.mem (read M c x) (cut M (Cantor M) P) ↔ R x
    rw [mem_cut _ hp, and_iff_right (hc.valid x hx)]
    constructor
    · rintro ⟨y,hy,he,hs⟩
      obtain rfl := hc.inject x y hx hy he.symm
      exact ((mem_cut _ hr x).mp hs).2
    · intro hs
      exact ⟨x,hx,rfl,(mem_cut _ hr x).mpr ⟨(mem_boards _ _).mpr hx.1,hs⟩⟩
  obtain ⟨U,B,den,agrees⟩ := internal_characteristic_open ad A
  let test (x : M.obj) := IU821FO.OpenAt U (0 : N M) (view M (read M c x))
  have ot : D (base M) test := by
    unfold test
    apply IU821FO.openD (RV.const _) (Num.const _) (RV.view _)
    obj311
  let V := cut M (Boards M d) test
  have open_iff (x : M.obj) (hx : Fits M d u x) : M.mem x V ↔ test x :=
     (mem_cut _ ot x).trans (and_iff_right ((mem_boards _ _).mpr hx.1))
  refine ⟨V,?_,(chart_generic hc den).mono fun x hx hd => ?_⟩
  · intro x hx hV
    obtain ⟨w,hw,hin⟩ := (open_iff x hx).mp hV
    obtain ⟨a,ha,had,n,good⟩ := hc.cont x hx _ hin
    exact ⟨a,ha,had,n,fun y hy hxy => (open_iff y hy).mpr ⟨w,hw,good y hy hxy⟩⟩
  · obtain ⟨a,ha⟩ := (real_iff _ _).mp (hc.valid x hx)
    have h : M.mem (read M c x) A ↔ test x := by
      change IU821FO.AllOpen B (view M (read M c x)) at hd
      change M.mem (read M c x) A ↔ IU821FO.OpenAt U 0 (view M (read M c x))
      rw [ha,view_eq] at hd ⊢
      exact agrees _ hd
    exact (repr x hx).symm.trans (h.trans (open_iff x hx).symm)

theorem singleton_marked_bp (hm : Mark M d u) (full : ¬ ∃ i, Free M d u i) :
    MarkedBP M d u := by
  obtain ⟨x,hx⟩ := hm.2
  have unique (y : M.obj) (hy : Fits M d u y) : x = y := by
    apply On.ext hx.1.1 hy.1.1
    intro i hi
    have pin : ∃ z, M.atPair u i z :=
      Classical.byContradiction fun hn => full ⟨i,hi,hn⟩
    obtain ⟨z,hz⟩ := pin
    rw [read_on hx.1.1 (hx.2 _ hz),read_on hy.1.1 (hy.2 _ hz)]
  intro R _
  by_cases hr : R x
  · refine ⟨Boards M d,(whole_patch hm).1,plain ?_⟩
    intro y hy
    exact ⟨fun _ => (mem_boards _ _).mpr hy.1,fun _ => unique y hy ▸ hr⟩
  · refine ⟨M.empty,?_,plain ?_⟩
    · exact fun y _ h => (M.empty_spec y h).elim
    · intro y hy
      exact ⟨fun he => (hr (unique y hy ▸ he)).elim,fun he => (M.empty_spec y he).elim⟩

/-- Fully discharges the actual model-relative Baire-property inlet
on any marked board over internally enumerated coordinates. -/
theorem marked_bp_of_AD (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) : MarkedBP M d u := by
  by_cases ex : ∃ i, Free M d u i
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨_,h⟩ := indices hi fi toN
    obtain ⟨_,hc⟩ := chart_exists h hm
    exact chart_marked_bp ad hc
  · exact singleton_marked_bp hm ex

theorem local_selection_of_AD (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) : LocalSelection M d u :=
  actual_selection ad hm fi toN (marked_bp_of_AD ad hm fi toN)

theorem Streams.of_regular_AD {layout : M.obj} (ad : AD M)
    (number : ∃ t, On M d t ∧ Injects M d t ∧ ∀ i, M.mem i d → M.mem (read M t i) M.omega)
    (rich : Rich M d layout) (regular : ∀ u, Mark M d u → CategoryRules M d u) :
    Streams M d layout := by
  refine ⟨number,rich,regular,?_⟩
  intro u hm
  obtain ⟨_,_,hf,ht⟩ := number
  exact marked_bp_of_AD ad hm hf ht

end IU311Internal

#print axioms IU311Internal.marked_bp_of_AD
#print axioms IU311Internal.local_selection_of_AD
#print axioms IU311Internal.Streams.of_regular_AD
