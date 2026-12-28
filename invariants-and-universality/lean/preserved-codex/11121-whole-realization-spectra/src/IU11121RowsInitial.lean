import IU11121RowsCondition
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


theorem initial_meas (bi : BorelI V.toSets i b) (sub : V.sub a i) (lo : LowerSet V i a) :
    V.mem a b := by
  by_cases top : ∃ t, V.mem t a ∧ ∀ y, V.mem y a → V.sub y t
  · obtain ⟨t,mt,h⟩ := top
    have ti := sub _ mt
    obtain ⟨w,hw⟩ := ray_at V i t
    apply sigma_cup bi.2.1 (bi.2.2.1 _ ⟨_,ti,hw⟩) (singleton_event bi ti)
    intro y
    rw [hw,singleton_iff V.laws]
    constructor
    · intro my
      by_cases eq : y = t
      · exact .inr eq
      exact .inl ⟨sub _ my,h _ my,eq⟩
    exact fun m => m.elim (fun k => lo _ _ k.1 mt k.2.1) fun eq => eq.symm ▸ mt
  obtain ⟨H,base⟩ := ray_base bi.1
  obtain ⟨u,hu⟩ := intersection V.laws H a
  have small : V.AtMost u V.omega := ZFCModel.trans
    (sub_bound (M := V) (b := H) (fun _ m => ((hu _).mp m).1)) base.2.1
  obtain ⟨R,hR⟩ := V.relate u b (V.env i) (fun s => Ray V.toSets (s 2) (s 0) (s 1))
    (by unfold Ray LT;int16410)
  obtain ⟨f,mf,ev⟩ := select hR (by
    intro t mt
    obtain ⟨w,hw⟩ := ray_at V i t
    exact ⟨_,bi.2.2.1 _ ⟨_,base.1 _ ((hu _).mp mt).1,hw⟩,hw⟩)
  change ∀ t, V.mem t u → Ray V.toSets i t (V.app f t) at ev
  obtain ⟨w,mw,un⟩ := small_cup bi.2.1 small mf
  have eq : w = a := by
    apply V.laws.ext
    intro x
    rw [un]
    constructor
    · rintro ⟨t,mt,hit⟩
      obtain ⟨mx,lt⟩ := (ev _ mt _).mp hit
      exact lo _ _ mx ((hu _).mp mt).2 lt.1
    intro mx
    have higher : ∃ y, V.mem y a ∧ LT V.toSets x y := by
      by_contra no
      exact top ⟨x,mx,fun y my => (reverse_cut (interval_cut bi.1 (sub _ mx))
        (interval_cut bi.1 (sub _ my))).mp fun h => no ⟨_,my,h⟩⟩
    obtain ⟨y,my,lt⟩ := higher
    obtain ⟨t,mt,xt,ty⟩ := base_between bi.1 base (sub _ mx) (sub _ my) lt
    have tu := (hu _).mpr ⟨mt,lo _ _ (base.1 _ mt) my ty.1⟩
    exact ⟨_,tu,(ev _ tu _).mpr ⟨sub _ mx,xt⟩⟩
  exact eq ▸ mw

def MonotoneCuts (V : ZFCModel.{0}) (i T f : V.obj) :=
  V.Map f i T ∧ (∀ x, V.mem x i → Cut V.toSets (V.app f x)) ∧
    ∀ x y, V.mem x i → V.mem y i → V.sub x y → V.sub (V.app f x) (V.app f y)

theorem cuts_below (bi : BorelI V.toSets i b) (mono : MonotoneCuts V i T f) (t : V.obj) :
    ∃ e, V.mem e b ∧ ∀ x, V.mem x e ↔ V.mem x i ∧ LT V.toSets (V.app f x) t := by
  obtain ⟨e,he⟩ := V.cut i (push f (V.env t))
    (fun z => ∃ y, V.atPair (z 1) (z 0) y ∧ LT V.toSets y (z 2)) (by unfold LT;int16410)
  have read (x) : V.mem x e ↔ V.mem x i ∧ LT V.toSets (V.app f x) t := by
    refine (he _).trans (and_congr_right fun mx => ?_)
    exact ⟨fun ⟨y,h,k⟩ => by rw [map_at mono.1 (show V.atPair f x y from h)];exact k,
      fun k => ⟨_,(mono.1.2 _ mx).2,k⟩⟩
  refine ⟨_,initial_meas bi (fun _ m => ((read _).mp m).1) ?_,read⟩
  intro x y mx my le
  obtain ⟨yi,lt⟩ := (read _).mp my
  exact (read _).mpr ⟨mx,strict_right (mono.2.2 _ _ mx yi le) lt⟩

end
end IU11121.Spectra.FreshRows
