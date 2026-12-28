import IU11121RowsFiberCompact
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

def WholeFiber (V : ZFCModel.{0}) (X Z A B : V.obj) :=
  ∀ u, V.mem u B ↔ V.mem u X ∧ ∀ w, V.mem w Z → V.sub u w → V.mem w A

theorem local_fiber (sp : Space V L Z) (sx : Space V J X) (sub : V.sub J L)
    (loc : Local V L Z A) : ∃ B, Local V J X B ∧ WholeFiber V X Z A B := by
  obtain ⟨B,rd⟩ := V.cut X (push Z (V.env A))
    (fun z => ∀ w, V.mem w (z 1) → V.sub (z 0) w → V.mem w (z 2)) (by sets16410)
  have read : WholeFiber V X Z A B := rd
  obtain ⟨_,K,fk,ctl⟩ := loc
  obtain ⟨I,it⟩ := intersection V.laws K J
  have fi := smaller_domain fk (show V.sub I K from fun _ m => ((it _).mp m).1)
    (show V.sub I J from fun _ m => ((it _).mp m).2)
  obtain ⟨R,df⟩ := difference V.laws L J
  have rl : V.sub R L := fun _ m => ((df _).mp m).1
  have move (u v) (mv : V.mem v X)
      (agree : ∀ i z, V.mem i I → (V.atPair u i z ↔ V.atPair v i z))
      (mu : V.mem u B) : V.mem v B := by
    obtain ⟨xu,all⟩ := (read _).mp mu
    refine (read _).mpr ⟨mv,?_⟩
    intro w mw vw
    have mapw := (sp _).mp mw
    have mapu := (sx _).mp xu
    obtain ⟨t,mt,tw⟩ := restricted mapw rl
    obtain ⟨z,mz,uz,tz⟩ := merge sub df mapu mt
    have m := (sp _).mpr mz
    refine (ctl z w m mw ?_).mp (all z m uz)
    intro i y mi
    have eq : V.app z i = V.app w i := by
      by_cases ij : V.mem i J
      · have e := (mapu.2 _ ij).2
        exact (map_at mz (uz _ e)).trans (map_at mapw
          (vw _ ((agree _ _ ((it _).mpr ⟨mi,ij⟩)).mp e))).symm
      have e := (mt.2 _ ((df _).mpr ⟨fk.1 _ mi,ij⟩)).2
      exact (map_at mz (tz _ e)).trans (map_at mapw (tw _ e)).symm
    exact ⟨fun e => (eq.symm.trans (map_at mz e)) ▸ (mapw.2 _ (fk.1 _ mi)).2,
      fun e => (eq.trans (map_at mapw e)) ▸ (mz.2 _ (fk.1 _ mi)).2⟩
  exact ⟨B,⟨fun _ m => ((read _).mp m).1,I,fi,fun _ _ mu mv e =>
    ⟨move _ _ mv e,move _ _ mu (fun _ _ m => (e _ _ m).symm)⟩⟩,read⟩

theorem closed_projection (std : StandardApp V) (sp : Space V L Z) (sx : Space V J X)
    (sub : V.sub J L) (fld : FieldOf V L Z c) (fld' : FieldOf V J X C)
    (closed : ProductClosed V Z c A) :
    ∃ B, ProductClosed V X C B ∧ ProjectSet V X A B := by
  obtain ⟨O,⟨F,mf,inc,un⟩,df⟩ := closed
  have loc (i) (mi : V.mem i V.omega) := (fld _).mp (mf.2 _ mi).1
  obtain ⟨R,rr⟩ := V.relate V.omega C (push X (push Z (V.env F)))
    (fun z => WholeFiber V (z 2) (z 3) (V.app (z 4) (z 0)) (z 1))
    (by unfold WholeFiber; solveTree11121 std)
  obtain ⟨G,mg,ev⟩ := select rr (by
    intro i mi
    obtain ⟨B,hb,rd⟩ := local_fiber sp sx sub (loc _ mi)
    exact ⟨B,(fld' _).mpr hb,rd⟩)
  have ig : Inc V.toSets G := by
    intro i mi x mx
    obtain ⟨xm,h⟩ := (ev _ mi x).mp mx
    exact (ev _ (V.laws.infinity.1.2 _ mi) x).mpr ⟨xm,fun _ m l => inc _ mi _ (h _ m l)⟩
  obtain ⟨B,pr⟩ := project_set V X A
  obtain ⟨U,du⟩ := difference V.laws X B
  refine ⟨B,⟨U,⟨G,mg,ig,?_⟩,?_⟩,pr⟩
  · intro x
    rw [du,pr]
    constructor
    · rintro ⟨mx,no⟩
      by_contra miss
      obtain ⟨w,mw,xw,wo⟩ := fiber_compact std sp sub ((sx _).mp mx) mf loc inc un (by
        intro i mi
        by_contra bad
        exact miss ⟨i,mi,(ev _ mi x).mpr ⟨mx,fun w m l => Classical.byContradiction fun n =>
          bad ⟨w,m,l,n⟩⟩⟩)
      exact no ⟨mx,w,(df _).mpr ⟨mw,wo⟩,xw⟩
    rintro ⟨i,mi,m⟩
    obtain ⟨mx,all⟩ := (ev _ mi x).mp m
    refine ⟨mx,?_⟩
    rintro ⟨_,w,mw,xw⟩
    obtain ⟨wz,no⟩ := (df _).mp mw
    exact no ((un _).mpr ⟨i,mi,all _ wz xw⟩)
  intro x
  rw [du,pr]
  exact ⟨fun h => ⟨h.1,fun m => m.2 h⟩, fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩⟩

end
end IU11121.Spectra.FreshRows
