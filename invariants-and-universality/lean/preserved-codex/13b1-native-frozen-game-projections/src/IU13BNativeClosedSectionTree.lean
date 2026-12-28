import IU13BRankAnalytic

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height

namespace IU13B1.NativeProjection

variable {M : ZFCModel.{0}} {F d Y R a X : M.obj}

def ClosedSectionTree (M : ZFCModel.{0}) (F d Y R a X : M.obj) :=
  ∀ i, M.mem i X ↔ M.mem i M.omega ∧
    ∃ n s b f, M.mem n M.omega ∧ M.Map s n M.omega ∧ M.mem s F ∧ M.atPair d s i ∧
      real M b ∧ same M n a b ∧ M.mem f Y ∧ M.sub s f ∧ M.atPair R b f

theorem exists_closedSectionTree (M : ZFCModel.{0}) (F d Y R a : M.obj) :
    ∃ X, ClosedSectionTree M F d Y R a X := by
  obtain ⟨X,h⟩ := M.cut M.omega (push F (push d (push Y (push R (push a (M.env M.omega))))))
    (fun u => ∃ n s b f, M.mem n (u 6) ∧ M.Map s n (u 6) ∧ M.mem s (u 1) ∧
      M.atPair (u 2) s (u 0) ∧ M.sub b (u 6) ∧ same M n (u 5) b ∧
      M.mem f (u 3) ∧ M.sub s f ∧ M.atPair (u 4) b f) (by unfold same; sets16410)
  exact ⟨X,fun i => (h i).trans (and_congr_right fun _ =>
    exists_congr fun n => exists_congr fun s => exists_congr fun b => exists_congr fun f =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_left fun _ => (M.laws.power_spec _ _).symm)⟩

private theorem domain_sub {s t n m : M.obj}
    (x : M.Map s n M.omega) (y : M.Map t m M.omega) (h : M.sub s t) : M.sub n m :=
  fun _ hi => (pair_domain y (h _ (x.2 _ hi).2)).1

private theorem common_length {n i : M.obj} (hn : M.mem n M.omega) (hi : M.mem i M.omega) :
    ∃ k, M.mem k M.omega ∧ M.sub n k ∧ M.sub i k := by
  rcases M.omega_ord.2.2 _ _ hn hi with e|e|e
  · exact ⟨n,hn,fun _ a => a,fun j a => e.symm ▸ a⟩
  · exact ⟨i,hi,fun j hj => M.omega_ord.2.1 _ hi _ e _ hj,fun _ a => a⟩
  · exact ⟨n,hn,fun _ a => a,fun j hj => M.omega_ord.2.1 _ hn _ e _ hj⟩

theorem closedSectionTree_valid (w : words M F) (dmap : M.Map d F M.omega) (dinj : M.InjOn d F)
    (code : ClosedSectionTree M F d Y R a X) : valid M F d X := by
  intro s t i j hs ht st di dj h
  obtain ⟨_,m,t',b,f,_,tm,ht',dj',br,ab,fy,tf,r⟩ := (code j).mp h
  have e := dinj _ _ ht ht' ((map_at dmap dj).trans (map_at dmap dj').symm)
  subst t'
  obtain ⟨n,hn,sm⟩ := (w _).mp hs
  exact (code i).mpr ⟨(pair_domain dmap di).2,n,s,b,f,hn,sm,hs,di,br,
    fun j hj => ab j (domain_sub sm tm st _ hj),fy,fun x xs => tf _ (st _ xs),r⟩

theorem closedSectionTree_branch (w : words M F) (dmap : M.Map d F M.omega)
    (dinj : M.InjOn d F) (y : Baire M Y) (cl : closed M Y R) (ar : real M a)
    (code : ClosedSectionTree M F d Y R a X) :
    branch M M.omega d X ↔ ∃ f, M.mem f Y ∧ M.atPair R a f := by
  constructor
  · rintro ⟨f,fm,hf⟩
    refine ⟨f,(y _).mpr fm,?_⟩
    apply Classical.byContradiction
    intro nr
    obtain ⟨n,i,hn,hi,c⟩ := cl _ _ ar ((y _).mpr fm) nr
    obtain ⟨k,hk,nk,ik⟩ := common_length hn hi
    obtain ⟨s,j,sm,sf,dj,jx⟩ := hf _ hk
    obtain ⟨_,m,t,b,g,_,tm,ht,dj',br,ab,gy,tg,good⟩ := (code _).mp jx
    have e := dinj _ _ ((w _).mpr ⟨k,hk,sm⟩) ht
      ((map_at dmap dj).trans (map_at dmap dj').symm)
    subst t
    have km := domain_sub sm tm (fun _ a => a)
    apply c _ _ br gy (fun j hj => ab j (km j (nk j hj))) _ good
    intro j hj
    exact (map_at fm (sf _ (sm.2 _ (ik j hj)).2)).trans
      (map_at ((y _).mp gy) (tg _ (sm.2 _ (ik j hj)).2)).symm
  · rintro ⟨f,fy,rf⟩
    have fm := (y _).mp fy
    refine ⟨f,fm,?_⟩
    intro n hn
    obtain ⟨s,sm,sf⟩ := restrict_map fm (M.omega_ord.1 _ hn)
    have hs := (w _).mpr ⟨n,hn,sm⟩
    obtain ⟨hi,q⟩ := dmap.2 _ hs
    exact ⟨s,_,sm,sf,q,(code _).mpr ⟨hi,n,s,a,f,hn,sm,hs,q,ar,(fun _ _ => Iff.rfl),fy,sf,rf⟩⟩

theorem closedSectionTree_WF {W : M.obj} (w : words M F) (dmap : M.Map d F M.omega)
    (dinj : M.InjOn d F) (y : Baire M Y) (cl : closed M Y R) (ar : real M a)
    (code : ClosedSectionTree M F d Y R a X) (wf : WF M F d W) :
    M.mem X W ↔ ¬∃ f, M.mem f Y ∧ M.atPair R a f := by
  rw [←closedSectionTree_branch w dmap dinj y cl ar code,wf]
  exact ⟨fun h => h.2.2,fun nb => ⟨
    (M.laws.power_spec _ _).mpr (fun i h => ((code i).mp h).1),
    closedSectionTree_valid w dmap dinj code,nb⟩⟩

end IU13B1.NativeProjection
