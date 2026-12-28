import IU11121RowsSplice
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem dual_order {rev : Bool} (pr : Probability V.toSets i b μ)
    (ma : V.mem a b) (mx : V.mem x b) (mz : V.mem z b)
    (sa : V.sub a z) (sx : V.sub x z)
    (hd : Diff V.toSets z a d) (hy : Diff V.toSets z x y)
    (le : DirectedLe V rev (V.app μ a) (V.app μ x)) :
    DirectedLe V (!rev) (V.app μ d) (V.app μ y) := by
  obtain ⟨md,ad⟩ := difference_law pr mz ma sa hd
  obtain ⟨my,xy⟩ := difference_law pr mz mx sx hy
  have c := pr.2.2.1
  cases rev
  · exact sum_reversal (c _ ma) (c _ md) (c _ mx) (c _ my) (c _ mz) ad xy le
  exact sum_reversal (c _ mx) (c _ my) (c _ ma) (c _ md) (c _ mz) xy ad le

theorem dual_panel (all : ProdSet V.toSets i i p) (box : ProdSet V.toSets u i t)
    (ui : V.sub u i) (ap : V.sub a p) (dif : Diff V.toSets p a e)
    (h : Panel V a u s) (k : Panel V e u r) : V.sub s t ∧ Diff V.toSets t s r := by
  constructor
  · intro z m
    obtain ⟨hit,x,y,rfl,mx⟩ := (h _).mp m
    exact (prod_mem box).mpr ⟨mx,((prod_mem all).mp (ap _ hit)).2⟩
  intro z
  constructor
  · intro m
    obtain ⟨hit,x,y,rfl,mx⟩ := (k _).mp m
    obtain ⟨hp,no⟩ := (dif _).mp hit
    exact ⟨(prod_mem box).mpr ⟨mx,((prod_mem all).mp hp).2⟩,fun l => no ((h _).mp l).1⟩
  rintro ⟨m,no⟩
  obtain ⟨x,y,mx,my,rfl⟩ := (box _).mp m
  exact (panel_read k _ _).mpr ⟨(dif _).mpr ⟨(prod_mem all).mpr ⟨ui _ mx,my⟩,
    fun l => no ((panel_read h _ _).mpr ⟨l,mx⟩)⟩,mx⟩

theorem dual_balance (law : Law V i b μ p d ρ) (ma : V.mem a d)
    (dif : Diff V.toSets p a e) (ba : Balance V i b μ ρ a) : Balance V i b μ ρ e := by
  intro rev u v r t mu mv panel box cmp
  have sig := law.1.2.1.1
  have ui := event_subset sig mu
  have vi := event_subset sig mv
  obtain ⟨s,ms,hs⟩ := panel_event law ma mu
  obtain ⟨w,dw⟩ := difference V.laws i v
  have mw := sig.2.2.1 _ _ _ sig.2.1 mv dw
  obtain ⟨l,hl⟩ := V.cartesian u w
  obtain ⟨z,hz⟩ := V.cartesian u i
  have me := law.2.1.2.1.2.2.1 _ _ _ law.2.1.2.1.2.1 ma dif
  have le : DirectedLe V (!rev) (V.app ρ s) (V.app ρ l) := by
    apply ba (!rev) _ _ _ _ mu mw hs hl
    intro x y mx sec
    obtain ⟨Y,dY⟩ := difference V.laws i y
    have hsY : SectionAt V.toSets i e x Y := by
      intro j
      rw [dY,sec,dif,prod_mem law.2.1.1]
      have := ui _ mx
      tauto
    have mY := section_measured law me (ui _ mx) hsY
    exact dual_order law.1.2.1 mY mv sig.2.1 (event_subset sig mY) vi
      (double_diff (fun _ h => ((sec _).mp h).1) dY) dw (cmp _ _ mx hsY)
  obtain ⟨sub,dt⟩ := dual_panel law.2.1.1 hz ui (event_subset law.2.1.2.1 ma) dif hs panel
  have sz : V.sub l z := by
    intro j m
    obtain ⟨x,y,mx,my,rfl⟩ := (hl _).mp m
    exact (prod_mem hz).mpr ⟨mx,((dw _).mp my).1⟩
  have db : Diff V.toSets z l t := by
    intro j
    constructor
    · intro m
      obtain ⟨x,y,mx,my,rfl⟩ := (box _).mp m
      exact ⟨(prod_mem hz).mpr ⟨mx,vi _ my⟩,fun n => ((dw _).mp ((prod_mem hl).mp n).2).2 my⟩
    rintro ⟨m,no⟩
    obtain ⟨x,y,mx,my,rfl⟩ := (hz _).mp m
    exact (prod_mem box).mpr ⟨mx,by
      by_contra bad
      exact no ((prod_mem hl).mpr ⟨mx,(dw _).mpr ⟨my,bad⟩⟩)⟩
  have cx := law.2.1.2.2.1
  have ans := dual_order law.2.2.1 ms (cx _ ⟨_,_,mu,mw,hl⟩) (cx _ ⟨_,_,mu,sig.2.1,hz⟩)
    sub sz dt db le
  rwa [Bool.not_not] at ans

end
end IU11121.Spectra.FreshRows
