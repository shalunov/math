import IU13BNativeRule5FixedRange
import IU13BNativeRule5QuotientLabels
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- A transitive image of a set in Vδ lies in Vδ. No prior bound on
the rank of the map or its codomain is needed. -/
theorem transitive_image_rank {δ H P T f : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (pr : V.mem P (V.app H δ)) (m : V.Map f P T) (onto : V.Onto f P T)
    (tr : V.isTrans T) : V.mem T (V.app H δ) := by
  classical
  obtain ⟨b,bd,pb⟩ := (h.2 _ (at_top _ _) _).mp pr
  have small := Labels.inaccessible_rank_stages_small d h bd
  obtain ⟨_,hm⟩ := h.1
  have closed (X : V.obj) (xt : V.sub X T) (xr : V.sub X (V.app H δ)) :
      V.mem X (V.app H δ) := by
    obtain ⟨r,rel⟩ := V.relate (V.app H b) δ (push X (push f (V.env H)))
      (fun s => ∀ y, V.mem y (s 2) → V.atPair (s 3) (s 0) y →
        ∃ R, V.atPair (s 4) (s 1) R ∧ V.mem y R) (by sets16410)
    change V.Rel (V.app H b) δ r (fun p i => ∀ y, V.mem y X → V.atPair f p y →
      ∃ R, V.atPair H i R ∧ V.mem y R) at rel
    obtain ⟨g,gm,hit⟩ := select rel (by
      intro p _
      by_cases ex : ∃ y, V.mem y X ∧ V.atPair f p y
      · obtain ⟨y,yx,py⟩ := ex
        obtain ⟨i,id,sub⟩ := (h.2 _ (at_top _ _) _).mp (xr _ yx)
        have si := inaccessible_succ_mem d id
        refine ⟨_,si,fun z _ pz => ⟨_,(hm.2 _ (below_top si)).2,?_⟩⟩
        rw [← map_at m pz,map_at m py]
        exact (h.2 _ (below_top si) _).mpr ⟨_,at_top _ _,sub⟩
      · exact ⟨V.omega,d.2.1,fun y yx py => (ex ⟨y,yx,py⟩).elim⟩)
    obtain ⟨i,id,upper⟩ := small_bound d small gm
    refine (h.2 _ (at_top _ _) _).mpr ⟨i,id,?_⟩
    intro y yx
    obtain ⟨p,pp,rfl⟩ := onto _ (xt _ yx)
    obtain ⟨R,read,yr⟩ := hit _ (pb _ pp) _ yx (m.2 _ pp).2
    rw [← map_at hm read] at yr
    exact h.mono d.1.1 (below_top id) (upper _ (pb _ pp)) _ yr
  refine closed T (fun _ x => x) ?_
  intro a at'
  apply Classical.byContradiction
  intro no
  obtain ⟨D,cut⟩ := V.cut T (V.env (V.app H δ)) (fun s => ¬V.mem (s 0) (s 1)) (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z T ∧ ¬V.mem z (V.app H δ) at cut
  have ad := (cut _).mpr ⟨at',no⟩
  obtain ⟨z,zd,min⟩ := V.laws.foundation D (fun eq => V.laws.empty_spec _ (eq ▸ ad))
  obtain ⟨zt,bad⟩ := (cut _).mp zd
  exact bad (closed z (tr _ zt) (fun x xz => Classical.byContradiction fun fail =>
    min _ xz ((cut _).mpr ⟨tr _ zt _ xz,fail⟩)))

theorem push_map {P Z T f G : V.obj} (m : V.Map f P Z) (g : V.Map G Z T) :
    ∃ c, V.Map c P T ∧ ∀ p, V.mem p P → V.app c p = V.app G (V.app f p) := by
  obtain ⟨r,rel⟩ := V.relate P T (push f (V.env G))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) y (s 1)) (by sets16410)
  change V.Rel P T r (fun p z => ∃ y, V.atPair f p y ∧ V.atPair G y z) at rel
  obtain ⟨c,cm,read⟩ := select rel (fun _ pp => ⟨_,(g.2 _ (m.2 _ pp).1).1,_,
    (m.2 _ pp).2,(g.2 _ (m.2 _ pp).1).2⟩)
  refine ⟨c,cm,?_⟩
  intro p pp
  obtain ⟨y,fy,gy⟩ := read _ pp
  rw [map_at m fy,map_at g gy]

end IU13B1.RankClock.Rule5
