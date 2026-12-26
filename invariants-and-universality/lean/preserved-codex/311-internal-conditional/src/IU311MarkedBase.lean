import IU311MarkedBP

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

variable {d u c f : M.obj}

def wordPreimage (M : Model.{u}) (d c : M.obj) (w : N M) :=
  cut M (Boards M d) (fun x => IU821FO.InCyl (view M (read M c x)) w)

theorem in_wordPreimage {x : M.obj} (hx : Fits M d u x) (w : N M) :
    M.mem x (wordPreimage M d c w) ↔ IU821FO.InCyl (view M (read M c x)) w := by
  unfold wordPreimage
  exact (mem_cut _ (IU821FO.inCylD (RV.view (by obj311)) (Num.const _)) x).trans
    (and_iff_right ((mem_boards _ _).mpr hx.1))

theorem chart_word_patch (hc : Chart M d u c) (w : N M) :
    Patch M d u (wordPreimage M d c w) := by
  constructor
  · intro x hx h
    obtain ⟨a,ha,ad,n,p⟩ := hc.cont x hx w ((in_wordPreimage hx w).mp h)
    exact ⟨a,ha,ad,n,fun y hy cy => (in_wordPreimage hy w).mpr (p y hy cy)⟩
  · obtain ⟨a,ha⟩ := IU821FO.realize w
    obtain ⟨x,hx,e⟩ := hc.onto a
    exact ⟨x,hx,(in_wordPreimage hx w).mpr (by rwa [e,view_eq])⟩

theorem chart_refines_patch (hc : Chart M d u c) {U : M.obj} (hU : Patch M d u U) :
    ∃ w : N M, ∀ x, Fits M d u x → IU821FO.InCyl (view M (read M c x)) w → M.mem x U := by
  obtain ⟨x,hx,hu⟩ := hU.2
  obtain ⟨a,ha,ad,n,q⟩ := hU.1 x hx hu
  obtain ⟨w,wi⟩ := hc.image x hx a ha ad n
  refine ⟨w,fun y hy h => ?_⟩
  obtain ⟨b,hb⟩ := (real_iff _ _).mp (hc.valid y hy)
  rw [hb,view_eq] at h
  obtain ⟨z,hz,cz,ez⟩ := wi b h
  have e := hc.inject y z hy hz (hb.trans ez.symm)
  exact e.symm ▸ q z hz cz

theorem chart_base (hc : Chart M d u c) : ∃ B, BaseOf M d u B := by
  have defn : V (base M) (fun i => wordPreimage M d c (asN M i)) := by
    unfold wordPreimage
    apply vCut (V.const _)
    apply IU821FO.inCylD (RV.view _) (Num.norm (V.root M)).up
    obj311
  obtain ⟨B,hB,b⟩ := map_exists M.omega defn
  refine ⟨B,hB,fun Q hQ => ?_⟩
  obtain ⟨w,h⟩ := chart_refines_patch hc hQ
  refine ⟨w,?_,?_⟩
  · rw [b _ w.ok,asN_v]
    exact chart_word_patch hc w
  · intro y hy hp
    rw [b _ w.ok,asN_v] at hp
    exact h y hy ((in_wordPreimage hy w).mp hp)

theorem only_marked_board (hm : Mark M d u) (full : ¬ ∃ i, Free M d u i) :
    ∃ x, Fits M d u x ∧ ∀ y, Fits M d u y → x = y := by
  obtain ⟨x,hx⟩ := hm.2
  refine ⟨x,hx,fun y hy => ?_⟩
  apply On.ext hx.1.1 hy.1.1
  intro i hi
  have pin : ∃ z, M.atPair u i z :=
    Classical.byContradiction fun hn => full ⟨i,hi,hn⟩
  obtain ⟨z,hz⟩ := pin
  rw [read_on hx.1.1 (hx.2 _ hz),read_on hy.1.1 (hy.2 _ hz)]

theorem marked_base (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) : ∃ B, BaseOf M d u B := by
  by_cases ex : ∃ i, Free M d u i
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨_,h⟩ := indices hi fi toN
    obtain ⟨_,hc⟩ := chart_exists h hm
    exact chart_base hc
  · obtain ⟨x,_,unique⟩ := only_marked_board hm ex
    obtain ⟨B,hB,spec⟩ := map_exists M.omega (V.const (Boards M d))
    refine ⟨B,hB,fun U hU => ⟨0,?_,fun y hy _ => ?_⟩⟩
    · rw [spec _ (0 : N M).ok]
      exact whole_patch hm
    · obtain ⟨t,ht,hu⟩ := hU.2
      rw [← unique y hy,unique t ht]
      exact hu

end IU311Internal

#print axioms IU311Internal.marked_base
