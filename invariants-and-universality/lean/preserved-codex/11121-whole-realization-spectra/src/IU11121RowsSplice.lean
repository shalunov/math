import IU11121RowsBalance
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


theorem panel_split (pr : Probability V.toSets p d ρ)
    (ml : V.mem l d) (mr : V.mem r d) (h : Panel V a u e)
    (hl : Panel V a s l) (hr : Panel V a t r)
    (cap : ∀ x, V.mem x s ↔ V.mem x u ∧ V.mem x v)
    (dif : Diff V.toSets u v t) : Add V.toSets (V.app ρ l) (V.app ρ r) (V.app ρ e) := by
  apply pr.2.2.2.2.2.1 _ _ _ ml mr
  · intro z m n
    obtain ⟨_,x,y,rfl,mx⟩ := (hl _).mp m
    exact ((dif _).mp ((panel_read hr x y).mp n).2).2 ((cap _).mp mx).2
  intro z
  constructor
  · intro m
    obtain ⟨ha,x,y,rfl,mx⟩ := (h _).mp m
    by_cases mv : V.mem x v
    · exact .inl ((panel_read hl x y).mpr ⟨ha,(cap _).mpr ⟨mx,mv⟩⟩)
    exact .inr ((panel_read hr x y).mpr ⟨ha,(dif _).mpr ⟨mx,mv⟩⟩)
  rintro (m|m)
  · obtain ⟨ha,x,y,rfl,mx⟩ := (hl _).mp m
    exact (panel_read h _ _).mpr ⟨ha,((cap _).mp mx).1⟩
  obtain ⟨ha,x,y,rfl,mx⟩ := (hr _).mp m
  exact (panel_read h _ _).mpr ⟨ha,((dif _).mp mx).1⟩

theorem box_panel (cyl : ProdSet V.toSets i v a) (box : ProdSet V.toSets u v e) (sub : V.sub u i) :
    Panel V a u e := by
  intro z
  constructor
  · intro m
    obtain ⟨x,y,mx,my,rfl⟩ := (box _).mp m
    exact ⟨(prod_mem cyl).mpr ⟨sub _ mx,my⟩,x,y,rfl,mx⟩
  rintro ⟨ma,x,y,rfl,mx⟩
  exact (prod_mem box).mpr ⟨mx,((prod_mem cyl).mp ma).2⟩

theorem transfer_panel (h : Panel V a u e)
    (eq : ∀ x y, V.mem x u → (V.atPair a x y ↔ V.atPair t x y)) : Panel V t u e := by
  intro z
  refine (h z).trans (and_congr_left ?_)
  rintro ⟨x,y,rfl,mx⟩
  exact eq x y mx

theorem splice_balance (law : Law V i b μ p d ρ)
    (mh : V.mem h b) (ma : V.mem a d) (me : V.mem e d) (mt : V.mem t d)
    (sp : Splice V h a e t) (ba : Balance V i b μ ρ a) (be : Balance V i b μ ρ e) :
    Balance V i b μ ρ t := by
  intro rev u v f z mu mv hp hb cmp
  have sig := law.1.2.1.1
  obtain ⟨s,ms,cap⟩ := cap_meas sig mu mh
  obtain ⟨w,dif⟩ := difference V.laws u h
  have mw := sig.2.2.1 _ _ _ mu mh dif
  obtain ⟨l,ml,hl⟩ := panel_event law ma ms
  obtain ⟨r,mr,hr⟩ := panel_event law me mw
  have left (x y) (mx : V.mem x s) : V.atPair a x y ↔ V.atPair t x y := by
    rw [sp]
    have := ((cap _).mp mx).2
    tauto
  have right (x y) (mx : V.mem x w) : V.atPair e x y ↔ V.atPair t x y := by
    rw [sp]
    have := ((dif _).mp mx).2
    tauto
  obtain ⟨x,bx⟩ := V.cartesian s v
  obtain ⟨y,by'⟩ := V.cartesian w v
  obtain ⟨A,cyl⟩ := V.cartesian i v
  have box := law.2.1.2.2.1
  refine directed_sum law.2.2.1 ml mr (panel_measured law mt mu hp)
    (box _ ⟨_,_,ms,mv,bx⟩) (box _ ⟨_,_,mw,mv,by'⟩) (box _ ⟨_,_,mu,mv,hb⟩)
    (panel_split law.2.2.1 ml mr hp (transfer_panel hl left) (transfer_panel hr right) cap dif)
    (panel_split law.2.2.1 (box _ ⟨_,_,ms,mv,bx⟩) (box _ ⟨_,_,mw,mv,by'⟩)
      (box_panel cyl hb (event_subset sig mu)) (box_panel cyl bx (event_subset sig ms))
      (box_panel cyl by' (event_subset sig mw)) cap dif) (ba rev _ _ _ _ ms mv hl bx ?_)
    (be rev _ _ _ _ mw mv hr by' ?_)
  · intro x S mx hs
    exact cmp _ S ((cap _).mp mx).1 fun y => (hs y).trans (and_congr_right fun _ => left x y mx)
  intro x S mx hs
  exact cmp _ S ((dif _).mp mx).1 fun y => (hs y).trans (and_congr_right fun _ => right x y mx)

end
end IU11121.Spectra.FreshRows
