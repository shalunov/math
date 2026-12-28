import IU11121RowsDisjoint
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


theorem glue_map (sig : Sigma V.toSets i b) (pc : Pieces V b a p)
    (mg : V.Map g V.omega T) (meas : ∀ n, V.mem n V.omega → Meas V.toSets i b y c (V.app g n)) :
    ∃ h, Meas V.toSets i b y c h ∧ ∀ n x, V.mem n V.omega → V.mem x (V.app p n) →
      V.app h x = V.app (V.app g n) x := by
  have ma := sig.2.2.2 _ _ pc.1 pc.2.1
  have m0 := V.laws.infinity.1.1
  obtain ⟨R,hR⟩ := V.relate i y (push p (push g (push a (V.env (V.app g V.empty)))))
    (fun z => (∃ n t f, V.atPair (z 2) n t ∧ V.mem (z 0) t ∧ V.atPair (z 3) n f ∧
      V.atPair f (z 0) (z 1)) ∨ (¬ V.mem (z 0) (z 4) ∧ V.atPair (z 5) (z 0) (z 1))) (by int16410)
  obtain ⟨h,mh,ev⟩ := select hR (by
    intro x mx
    by_cases m : V.mem x a
    · obtain ⟨n,mn,hit⟩ := (pc.2.1 _).mp m
      have val := (meas _ mn).1.2 _ mx
      exact ⟨_,val.1,.inl ⟨_,_,_,(pc.1.2 _ mn).2,hit,(mg.2 _ mn).2,val.2⟩⟩
    have val := (meas _ m0).1.2 _ mx
    exact ⟨_,val.1,.inr ⟨m,val.2⟩⟩)
  have onP (n x) (mn : V.mem n V.omega) (hit : V.mem x (V.app p n)) :
      V.app h x = V.app (V.app g n) x := by
    have mx := event_subset sig (pc.1.2 _ mn).1 _ hit
    obtain ⟨j,t,f,pt,m,gf,out⟩ := (ev _ mx).resolve_right (fun k =>
      k.1 ((pc.2.1 _).mpr ⟨n,mn,hit⟩))
    have mj := (pair_domain pc.1 pt).1
    rw [← map_at pc.1 pt] at m
    rw [pc.2.2 _ _ _ mn mj hit m]
    rw [← map_at mg gf] at out
    exact (map_at (meas _ mj).1 out).symm
  refine ⟨_,⟨mh,?_⟩,onP⟩
  intro u mu
  obtain ⟨Q,hQ⟩ := V.relate V.omega b (push p (push g (push u (V.env i))))
    (fun z => ∃ w f e, V.atPair (z 2) (z 0) w ∧ V.atPair (z 3) (z 0) f ∧
      Pull V (z 5) f (z 4) e ∧ Intersection V.toSets w e (z 1))
    (by unfold Pull Intersection;int16410)
  obtain ⟨v,mv,read⟩ := select hQ (by
    intro n mn
    obtain ⟨e,me,pre⟩ := (meas _ mn).2 _ mu
    obtain ⟨t,mt,cap⟩ := cap_meas sig (pc.1.2 _ mn).1 me
    exact ⟨_,mt,_,_,_,(pc.1.2 _ mn).2,(mg.2 _ mn).2,(pull_iff (meas _ mn).1).mpr pre,cap⟩)
  have cell (n) (mn : V.mem n V.omega) (x) :
      V.mem x (V.app v n) ↔ V.mem x (V.app p n) ∧ V.mem (V.app h x) u := by
    obtain ⟨w,f,e,hp,hg,pre,cap⟩ := read n mn
    change V.atPair p n w at hp
    change V.atPair g n f at hg
    rw [← map_at pc.1 hp] at cap
    rw [← map_at mg hg] at pre
    refine (cap x).trans (and_congr_right fun hit => ?_)
    rw [onP _ _ mn hit]
    exact ((pull_iff (meas _ mn).1).mp pre x).trans
      (and_iff_right (event_subset sig (pc.1.2 _ mn).1 _ hit))
  obtain ⟨w,mw,un⟩ := union_event sig mv
  obtain ⟨e,me,pre⟩ := (meas _ m0).2 _ mu
  obtain ⟨l,dl⟩ := difference V.laws e a
  obtain ⟨s,ms,cup⟩ := IU11122.prefix_event_pair sig mw (sig.2.2.1 _ _ _ me ma dl)
  refine ⟨_,ms,?_⟩
  intro x
  have off (mx : V.mem x i) (no : ¬ V.mem x a) :
      V.app h x = V.app (V.app g V.empty) x := by
    rcases ev _ mx with ⟨n,t,f,pt,m,_⟩|k
    · exact (no ((pc.2.1 _).mpr ⟨_,(pair_domain pc.1 pt).1,by rw [map_at pc.1 pt];exact m⟩)).elim
    exact (map_at (meas _ m0).1 k.2).symm
  rw [cup,un,dl,pre]
  constructor
  · rintro (⟨n,mn,m⟩|⟨⟨mx,hit⟩,no⟩)
    · obtain ⟨hit,mem⟩ := (cell _ mn _).mp m
      exact ⟨event_subset sig (pc.1.2 _ mn).1 _ hit,mem⟩
    exact ⟨mx,by rw [off mx no];exact hit⟩
  rintro ⟨mx,hit⟩
  by_cases m : V.mem x a
  · obtain ⟨n,mn,mem⟩ := (pc.2.1 _).mp m
    exact .inl ⟨_,mn,(cell _ mn _).mpr ⟨mem,hit⟩⟩
  exact .inr ⟨⟨mx,by rwa [off mx m] at hit⟩,m⟩

end
end IU11121.Spectra.FreshRows
