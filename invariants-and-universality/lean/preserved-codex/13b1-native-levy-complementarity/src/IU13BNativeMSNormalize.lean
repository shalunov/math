import IU13BNativeMSNormal

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem measure_bound_has_later {k U a : M.obj}
    (hU : Ultra M k U) (hk : M.Ordinal k) (ha : M.mem a k) :
    ∃ d, M.mem d k ∧ M.mem a d := by
  classical
  by_contra H
  obtain ⟨Y,hy,p⟩ := ultra_tail hU hk ha
  obtain ⟨b,hb,ne⟩ := hU.free _ hy a
  rcases hk.2.2 _ _ ha (hU.sets _ hy _ hb) with e | e | e
  · exact ne e.symm
  · exact H ⟨_,hU.sets _ hy _ hb,e⟩
  · exact p _ hb e

theorem normalize_actual_measure {k : M.obj} (H : Measurable M k) :
    ∃ μ, Ultra M k μ ∧ NormalMeasure M k μ := by
  obtain ⟨card,hω,U,u⟩ := H
  obtain ⟨f,hf,unbounded,least⟩ := original_measure_least_unbounded u card.1 hω
  obtain ⟨μ,p⟩ := push_measure_object (M := M) k U k f
  refine ⟨μ,⟨⟨⟨k,push_measure_total u hf p⟩,fun _ h => ((p _).mp h).1,?_,?_⟩,?_,?_,?_⟩,
    normal_measure_from_least u hf p least⟩
  · intro X hx a
    obtain ⟨sub,Y,hy,hY⟩ := (p X).mp hx
    by_cases ha : M.mem a k
    · obtain ⟨d,hd,ad⟩ := measure_bound_has_later u card.1 ha
      obtain ⟨D,hD,avoid⟩ := unbounded d hd
      obtain ⟨Z,hZ,zy,zd⟩ := u.inter _ _ hy hD
      obtain ⟨z,hz,_⟩ := u.free _ hZ M.empty
      obtain ⟨b,fb,xb⟩ := (hY _ (u.sets _ hZ _ hz)).mp (zy _ hz)
      refine ⟨b,xb,fun e => ?_⟩
      have eq : M.app f z = a := (map_at hf fb).trans e
      exact avoid _ (zd _ hz) (eq.symm ▸ ad)
    · obtain ⟨z,hz,_⟩ := u.free _ hy M.empty
      obtain ⟨b,_,xb⟩ := (hY _ (u.sets _ hy _ hz)).mp hz
      exact ⟨b,xb,fun e => ha (e ▸ sub _ xb)⟩
  · intro X Y hx hy
    obtain ⟨sx,A,ha,pA⟩ := (p X).mp hx
    obtain ⟨_,B,hb,pB⟩ := (p Y).mp hy
    obtain ⟨C,hC⟩ := M.cut X (M.env Y) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    change ∀ c, M.mem c C ↔ M.mem c X ∧ M.mem c Y at hC
    obtain ⟨Z,hz,sa,sb⟩ := u.inter _ _ ha hb
    obtain ⟨D,hD⟩ := pull_rows (M := M) k f C
    have DZ : M.mem D U := u.up Z D hz (fun z hz' => by
      have zk := u.sets _ hz _ hz'
      obtain ⟨a,fa,xa⟩ := (pA _ zk).mp (sa _ hz')
      obtain ⟨b,fb,yb⟩ := (pB _ zk).mp (sb _ hz')
      have e := (map_at hf fa).symm.trans (map_at hf fb)
      exact (hD _).mpr ⟨zk,a,fa,(hC _).mpr ⟨xa,e.symm ▸ yb⟩⟩)
      (fun z hz' => ((hD z).mp hz').1)
    exact ⟨C,(p _).mpr ⟨fun c hc => sx _ ((hC c).mp hc).1,
      (largePull_iff_row u hD).mpr DZ⟩,
      fun c hc => ((hC c).mp hc).1,fun c hc => ((hC c).mp hc).2⟩
  · intro X Y hx XY Yk
    obtain ⟨_,A,ha,q⟩ := (p X).mp hx
    obtain ⟨B,hB⟩ := pull_rows (M := M) k f Y
    have hb := u.up A B ha (fun a aa => by
      have ak := u.sets _ ha _ aa
      obtain ⟨b,fb,xb⟩ := (q _ ak).mp aa
      exact (hB _).mpr ⟨ak,_,fb,XY _ xb⟩) (fun a aa => ((hB a).mp aa).1)
    exact (p _).mpr ⟨Yk,(largePull_iff_row u hB).mpr hb⟩
  · intro X xk
    obtain ⟨Y,hY,h⟩ := pull_decide u hf (X := X)
    rcases h with a|a
    · exact .inl ((p _).mpr ⟨xk,a⟩)
    · exact .inr ⟨Y,(p _).mpr ⟨fun b hb => ((hY b).mp hb).1,a⟩,fun b hb => ((hY b).mp hb).2⟩
  · intro d g hd hg
    exact push_measure_complete u hf p hd hg

end IU13B1.Large
