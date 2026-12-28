import IU11121RowsBase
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


def RayTable (V : ZFCModel.{0}) (i y c f r : V.obj) :=
  V.Map f y i ∧ V.Map r i c ∧
  ∀ t, V.mem t i → ∀ z, V.mem z (V.app r t) ↔ V.mem z y ∧ LT V.toSets (V.app f z) t

theorem ray_table (bi : BorelI V.toSets i b) (mf : Meas V.toSets y c i b f) :
    ∃ r, RayTable V i y c f r := by
  obtain ⟨T,hT⟩ := V.relate i c (push y (V.env f))
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧
      ∃ d, V.atPair (s 3) z d ∧ LT V.toSets d (s 0)) (by unfold LT; sets16410)
  obtain ⟨r,mr,read⟩ := select hT (by
    intro t mt
    obtain ⟨a,ray⟩ := ray_at V i t
    obtain ⟨e,me,pre⟩ := mf.2 _ (bi.2.2.1 _ ⟨_,mt,ray⟩)
    refine ⟨_,me,fun z => (pre _).trans (and_congr_right fun mz => ?_)⟩
    rw [ray,and_iff_right (mf.1.2 _ mz).1]
    exact ⟨fun h => ⟨_,(mf.1.2 _ mz).2,h⟩,fun ⟨_,e,h⟩ => (map_at mf.1 e).symm ▸ h⟩)
  refine ⟨r,mf.1,mr,fun t mt z => (read _ mt _).trans (and_congr_right fun mz => ?_)⟩
  exact ⟨fun ⟨_,e,h⟩ => (map_at mf.1 e).symm ▸ h,fun h => ⟨_,(mf.1.2 _ mz).2,h⟩⟩

theorem ray_incl (tab : RayTable V i y c f r) (ma : V.mem a i) (md : V.mem d i)
    (h : V.sub a d) : V.sub (V.app r a) (V.app r d) := by
  intro z hz
  obtain ⟨m,lt⟩ := (tab.2.2 a ma z).mp hz
  exact (tab.2.2 d md z).mpr ⟨m,strict_left lt h⟩

theorem ray_chain (int : Interval V.toSets i) (tab : RayTable V i y c f r)
    (ma : V.mem a i) (md : V.mem d i) :
    V.sub (V.app r a) (V.app r d) ∨ V.sub (V.app r d) (V.app r a) :=
  (cut_total (interval_cut int ma) (interval_cut int md)).imp
    (ray_incl tab ma md) (ray_incl tab md ma)

theorem ray_approach (l : Leb V.toSets i b μ) (pr : Probability V.toSets y c ν)
    (tab : RayTable V i y c f r)
    (down : ∀ d, V.mem d i → LT V.toSets d t → V.sub (V.app r d) a)
    (ne : ∃ d, V.mem d i ∧ LT V.toSets d t)
    (cover : ∀ z, V.mem z a → ∃ d, V.mem d i ∧ LT V.toSets d t ∧
      V.mem z (V.app r d))
    (q : V.obj) (hit : V.mem q (V.app ν a)) :
    ∃ d, V.mem d i ∧ LT V.toSets d t ∧ V.mem q (V.app ν (V.app r d)) := by
  obtain ⟨H,base⟩ := ray_base l.1.1
  obtain ⟨T,ht⟩ := V.cut H (V.env t)
    (fun s => LT V.toSets (s 0) (s 1)) (by unfold LT; sets16410)
  have ok (d) : V.mem d T ↔ V.mem d H ∧ LT V.toSets d t := ht d
  have ti : V.sub T i := fun _ m => base.1 _ ((ok _).mp m).1
  have small := ZFCModel.trans (sub_bound (M := V) (a := T)
    (fun _ m => ((ok _).mp m).1)) base.2.1
  obtain ⟨d,md,sub⟩ := ne
  obtain ⟨j,mj,lt⟩ := base_below l.1.1 base md
  have mj' := (ok j).mpr ⟨mj,strict_left lt sub.1⟩
  obtain ⟨u,hu⟩ := V.relate T c (V.env r) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel T c u (V.atPair r) at hu
  have eq {t e} (m : V.atPair r t e) := map_at tab.2.1 m
  have cov (z) : V.mem z a ↔ ∃ d, V.mem d T ∧ ∀ e, V.atPair r d e → V.mem z e := by
    constructor
    · intro h
      obtain ⟨d,md,sub,hit'⟩ := cover _ h
      obtain ⟨mz,less⟩ := (tab.2.2 _ md _).mp hit'
      obtain ⟨w,mw,lo,hi⟩ := base_between l.1.1 base (tab.1.2 _ mz).1 md less
      have wi := base.1 _ mw
      exact ⟨w,(ok w).mpr ⟨mw,strict_left hi sub.1⟩,
        fun e he => (eq he) ▸ (tab.2.2 _ wi _).mpr ⟨mz,lo⟩⟩
    rintro ⟨d,md,h⟩
    exact down _ (ti d md) ((ok d).mp md).2 _ (h _ (tab.2.1.2 _ (ti _ md)).2)
  obtain ⟨w,e,mw,_,we,h⟩ := chain_cover pr small ⟨j,mj'⟩ hu (fun _ m => ⟨_,tab.2.1.2 _ (ti _ m)⟩)
    (fun d t _ _ m n h k => by rw [← eq h,← eq k];exact ray_chain l.1.1 tab (ti _ m) (ti _ n))
    (fun _ _ _ _ h k => (eq h).symm.trans (eq k)) cov hit
  exact ⟨_,ti _ mw,((ok _).mp mw).2,by rw [eq we];exact h⟩

end
end IU11121.Spectra.FreshRows
