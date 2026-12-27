import IU11121RowsAxisRead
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


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include G P

theorem point_probes (arr : ArrayBit R U') (col : Col V w j l m) (hm : V.mem m k)
    (ps : PlaneSample V j x b g i B μ t D z ρ) (rp : RealPair R U' l I' B' μ' X' Y')
    (sq : ProdSet V.toSets V.omega V.omega Q) (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q)
    (mn : V.mem n V.omega) (md : V.mem d V.omega)
    (point : PointTest R j x b z ρ w a r)
    (da : ∀ x y, V.atPair a x y ↔ (V.mem x i ∧ Probe V F n s x) ∧ (V.mem y i ∧ Probe V F d v y)) :
    W.mem (R.old r) R.G ↔ Probe W (R.old F) (R.old n) (R.old s) (W.app X' (R.old m)) ∧
      Probe W (R.old F) (R.old d) (R.old v) (W.app Y' (R.old m)) := by
  obtain ⟨_,_,_,e,p,_,pe,wide,_,read⟩ := point
  obtain ⟨_,_,_,_,_,_,A,rank,unit,_,_,_,_,_,_,_,_,ax,ay,lx,ly,ev⟩ := ps
  obtain ⟨lb,_,_,_,_,_,_,A',rank',_,_,outX,outY⟩ := rp
  obtain ⟨a₁,m₁,d₁,r₁⟩ := axis_probe R G P A A' arr rank unit rank' lb.1.1 wide col hm
    lx outX sq mf of' mn s
  obtain ⟨a₂,m₂,d₂,r₂⟩ := axis_probe R G P A A' arr rank unit rank' lb.1.1 wide col hm
    ly outY sq mf of' md v
  have cap : Intersection V.toSets a₁ a₂ e := by
    intro o
    rw [pe,d₁,d₂]
    constructor
    · rintro ⟨mo,mem⟩
      rw [ev.2 _ mo] at mem
      obtain ⟨x,y⟩ := (da _ _).mp mem
      exact ⟨⟨mo,x⟩,mo,y⟩
    rintro ⟨⟨mo,x⟩,_,y⟩
    rw [ev.2 _ mo]
    exact ⟨mo,(da _ _).mpr ⟨x,y⟩⟩
  rw [← read,read_meet R G P wide m₁ m₂ cap,r₁,r₂]

theorem point_window (arr : ArrayBit R U') (col : Col V w j l m) (hm : V.mem m k)
    (ps : PlaneSample V j x b g i B μ t D z ρ) (rp : RealPair R U' l I' B' μ' X' Y')
    (sq : ProdSet V.toSets V.omega V.omega Q) (book : Catalog V Q L J E I F)
    (mn : V.mem n V.omega) (point : PointTest R j x b z ρ w a r)
    (da : ∀ x y, V.atPair a x y ↔ V.mem x i ∧ V.mem y i ∧ Window V F I u n x y) :
    W.mem (R.old r) R.G ↔ Window W (R.old F) (R.old I) (R.old u) (R.old n)
        (W.app X' (R.old m)) (W.app Y' (R.old m)) := by
  obtain ⟨d,s,v,md,row⟩ := catalog_row book mn
  obtain ⟨_,_,_,mf,of',mF,_⟩ := book
  rw [window_lift R mF row mn]
  by_cases eu : u = V.empty
  · simp only [eu,forall_true_left]
    apply point_probes R G P arr col hm ps rp sq mf of' md md point
    intro x y
    rw [da,window_iff mF row mn]
    simp only [eu,forall_true_left]
    tauto
  have zero : V.mem V.empty V.omega := V.laws.infinity.1.1
  have plain (y) : Probe V I V.empty s y := fun _ _ m _ => (V.laws.empty_spec _ m).elim
  have old (y) : Probe W (R.old I) (R.old V.empty) (R.old s) y := by
    rw [lift_empty]
    exact fun _ _ m _ => (W.laws.empty_spec _ m).elim
  rw [point_probes R G P arr col hm ps rp sq mf of' zero md point (s := s) (v := v) (by
    intro x y
    rw [da,window_iff mF row mn,and_iff_left (plain x)]
    tauto),and_iff_right (old _),and_iff_right (fun h => (eu h).elim)]

end
end IU11121.Spectra.FreshRows
