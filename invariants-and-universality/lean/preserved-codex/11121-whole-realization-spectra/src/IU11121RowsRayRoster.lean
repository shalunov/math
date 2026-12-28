import IU11121RowsChainTransfer
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def RayRoster (V : ZFCModel.{0}) (i o p d e ρ ν f g : V.obj) :=
  V.Map f o d ∧ V.Map g o d ∧ ∀ q, V.mem q o →
    LowerSide V i (V.app f q) ∧ StripMatch V e ρ (V.app f q) ν (V.app g q) ∧
    ∀ z, V.mem z (V.app g q) ↔ V.mem z p ∧
      ∃ x y, z = V.ordered x y ∧ ¬ V.mem q y

theorem unit_countable (ho : UnitOne V.toSets o) : V.AtMost o V.omega := by
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  refine ZFCModel.trans (sub_bound ?_) (V.omega_square sq)
  intro q mq
  obtain ⟨a,b,⟨ma,mb,_,rfl⟩,_⟩ := ((ho _).mp mq).1
  exact (sq _).mpr ⟨a,b,ma,mb,rfl⟩

theorem ray_roster (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d) (o : V.obj) :
    ∃ f g, RayRoster V i o p d e ρ ν f g := by
  obtain ⟨r,hr⟩ := V.relate o d (V.env p)
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧
      ∃ x y, z = V.ordered x y ∧ ¬ V.mem (s 0) y) (by sets16410)
  obtain ⟨g,mg,rg⟩ := select hr (by
    intro q _
    obtain ⟨w,mw,rw⟩ := complement_query law.1.1 q
    obtain ⟨a,ha⟩ := V.cartesian i w
    refine ⟨_,law.2.1.2.2.1 a ⟨_,_,law.1.2.1.1.2.1,mw,ha⟩,?_⟩
    intro z
    constructor
    · intro m
      obtain ⟨x,y,mx,my,rfl⟩ := (ha _).mp m
      obtain ⟨yi,ny⟩ := (rw _).mp my
      exact ⟨(prod_mem law.2.1.1).mpr ⟨mx,yi⟩,_,_,rfl,ny⟩
    rintro ⟨m,x,y,rfl,k⟩
    obtain ⟨mx,my⟩ := (prod_mem law.2.1.1).mp m
    exact (prod_mem ha).mpr ⟨mx,(rw _).mpr ⟨my,k⟩⟩)
  obtain ⟨s,hs⟩ := V.relate o d (push g (push i (push e (push ρ (V.env ν)))))
    (fun v => ∃ t, V.atPair (v 2) (v 0) t ∧ LowerSide V (v 3) (v 1) ∧
      RawStrip V (v 4) (v 5) (v 1) (v 6) t ∧ RawStrip V (v 4) (v 6) t (v 5) (v 1))
    (by unfold LowerSide RawStrip Intersection;sets16410)
  have al := sigma_field pr.1
  have cr := probability_charge law.2.2.1
  have cn := probability_charge pr
  obtain ⟨f,mf,rf⟩ := select hs (by
    intro q mq
    obtain ⟨t,mt,lt,read⟩ := lower_representation law pr mar be se ed (mg.2 _ mq).1
    exact ⟨_,mt,_,(mg.2 _ mq).2,lt,
      (strip_read al cr cn ed mt (mg.2 _ mq).1).mpr fun _ m => (read _ m).le,
      (strip_read al cn cr ed (mg.2 _ mq).1 mt).mpr fun _ m => (read _ m).ge⟩)
  refine ⟨_,_,mf,mg,?_⟩
  intro q mq
  obtain ⟨t,gt,lt,one,two⟩ := rf _ mq
  change V.atPair g q t at gt
  rw [← map_at mg gt] at one two
  exact ⟨lt,fun _ m =>
    le_antisymm ((strip_read al cr cn ed (mf.2 _ mq).1 (mg.2 _ mq).1).mp one _ m)
      ((strip_read al cn cr ed (mg.2 _ mq).1 (mf.2 _ mq).1).mp two _ m),rg _ mq⟩

theorem ray_member (ro : RayRoster V i o p d e ρ ν f g)
    (prod : ProdSet V.toSets i i p) (mq : V.mem q o) (x y : V.obj) :
    V.atPair (V.app g q) x y ↔ V.mem x i ∧ V.mem y i ∧ ¬ V.mem q y := by
  refine ((ro.2.2 _ mq).2.2 _).trans ?_
  rw [prod_mem prod]
  constructor
  · rintro ⟨⟨mx,my⟩,x',y',eq,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨mx,my,h⟩
  exact fun h => ⟨⟨h.1,h.2.1⟩,_,_,rfl,h.2.2⟩

end
end IU11121.Spectra.FreshRows
