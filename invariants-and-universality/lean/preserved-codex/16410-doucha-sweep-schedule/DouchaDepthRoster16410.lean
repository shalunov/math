import DouchaDepthSeams16410

/-! The actual sorted internal roster of one positive tree depth. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def CutLE (M : ZFCModel.{0}) (a b : M.obj) : Prop := a = b ∨ M.mem a b

private theorem peer_at {N space parent depth paths lo hi s t j : M.obj}
    (T : InternalParentCode M N space parent depth paths)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sn : M.mem s N) (tn : M.mem t N) (depthEq : M.app depth s = M.app depth t)
    (left : InNode M lo hi s j) (right : InNode M lo hi t j) : s = t := by
  rcases depth_oriented_overlap M T G sn tn (.inl depthEq.symm) left right with eq|anc
  · exact eq
  · exact (not_self M _ (depthEq.symm ▸ ancestor_depth_lt T sn anc)).elim

private theorem left_is_row {U : GroupCode M} {B n scan N space parent depth paths lo hi val t : M.obj}
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (tn : M.mem t N) (ne : t ≠ M.empty) : InNode M lo hi t (M.app lo t) :=
  ⟨T.nonempty_nonroot t tn ne,not_self M _⟩

/-- Different same-depth peers with increasing left cuts have disjoint
half-open intervals; adjoining intervals are allowed. -/
theorem peer_end_le_next_start {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val s t : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sn : M.mem s N) (tn : M.mem t N) (tne : t ≠ M.empty)
    (dep : M.app depth s = M.app depth t) (ord : M.mem (M.app lo s) (M.app lo t)) :
    CutLE M (M.app hi s) (M.app lo t) := by
  have nPlus := M.laws.infinity.1.2 _ hn
  have hw := M.omega_ord.1 _ nPlus _ (T.hiMap.2 _ sn).1
  have lw := M.omega_ord.1 _ nPlus _ (T.loMap.2 _ tn).1
  rcases M.omega_ord.2.2 _ _ hw lw with eq|lt|bad
  · exact .inl eq
  · exact .inr lt
  · have InS : InNode M lo hi s (M.app lo t) :=
      ⟨bad,fun e => not_self M _ (M.omega_ord.2.1 _ lw _ ord _ e)⟩
    have eq := peer_at T.parentCode G sn tn dep InS (left_is_row T tn tne)
    exact (not_self M _ ((congrArg (M.app lo) eq) ▸ ord)).elim

structure DepthRoster (M : ZFCModel.{0}) (N depth lo hi level len A f : M.obj) : Prop where
  length : M.mem len M.omega
  levelSet : ∀ t, M.mem t A ↔ M.mem t N ∧ M.app depth t = level
  map : M.Map f len A
  onto : M.Onto f len A
  increasing : ∀ i j, M.mem i len → M.mem j len →
    (M.mem i j ↔ M.mem (M.app lo (M.app f i)) (M.app lo (M.app f j)))
  separated : ∀ i j, M.mem i len → M.mem j len → M.mem i j →
    CutLE M (M.app hi (M.app f i)) (M.app lo (M.app f j))

/-- Enumerate precisely the nodes at one positive internal depth, by
ranking their actual left endpoint objects and then reading them back. -/
theorem sorted_depth_roster {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val level : M.obj}
    (hn : M.mem n M.omega) (nz : level ≠ M.empty)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (G : TreeIntervalGeometry M N depth paths lo hi) :
    ∃ len A f, DepthRoster M N depth lo hi level len A f := by
  obtain ⟨A,levelRead⟩ := M.cut N (push depth (M.env level))
    (fun e => M.atPair (e 1) (e 0) (e 2)) (by sets16410)
  have onLevel (t : M.obj) : M.mem t A ↔ M.mem t N ∧ M.app depth t = level := by
    refine (levelRead t).trans ⟨?_,?_⟩
    · rintro ⟨inN,h⟩
      exact ⟨inN,map_at T.parentCode.depthMap h⟩
    · rintro ⟨inN,h⟩
      exact ⟨inN,h ▸ (T.parentCode.depthMap.2 _ inN).2⟩
  have notRoot (t : M.obj) (tA : M.mem t A) : t ≠ M.empty := by
    intro eq
    have h := ((onLevel t).mp tA).2
    rw [eq,T.parentCode.depthRoot] at h
    exact nz h.symm
  have unique (x y : M.obj) (xa : M.mem x A) (ya : M.mem y A) (eq : M.app lo x = M.app lo y) :
      x = y := by
    have h := (onLevel x).mp xa
    have k := (onLevel y).mp ya
    exact peer_at T.parentCode G h.1 k.1 (h.2.trans k.2.symm)
      (left_is_row T h.1 (notRoot x xa)) (eq.symm ▸ left_is_row T k.1 (notRoot y ya))
  obtain ⟨C,reads⟩ := M.cut (M.succ n) (push A (M.env lo))
    (fun e => ∃ t, M.mem t (e 1) ∧ M.atPair (e 2) t (e 0)) (by sets16410)
  change ∀ c, M.mem c C ↔ M.mem c (M.succ n) ∧ ∃ t, M.mem t A ∧ M.atPair lo t c at reads
  have nPlus := M.laws.infinity.1.2 _ hn
  have sub : M.sub C (M.succ n) := fun c h => ((reads c).mp h).1
  obtain ⟨len,lenω,ceq⟩ := finite_of_le (sub_bound sub) nPlus
  have cω (c : M.obj) (h : M.mem c C) : M.mem c M.omega := M.omega_ord.1 _ nPlus _ (sub c h)
  obtain ⟨r,RR⟩ := M.relate C C (M.env C) (fun e => M.mem (e 0) (e 1)) (by sets16410)
  have rel (x y : M.obj) (hx : M.mem x C) (hy : M.mem y C) : M.atPair r x y ↔ M.mem x y :=
    RR.2 _ _ hx hy
  have order : M.WellOrder C r := by
    refine ⟨?_,fun x hx p => not_self M x ((rel x x hx hx).mp p),?_⟩
    · intro x y hx hy
      rw [rel _ _ hx hy,rel _ _ hy hx]
      exact M.omega_ord.2.2 _ _ (cω x hx) (cω y hy)
    · rintro S inc ⟨x,hx⟩
      obtain ⟨z,hz,H⟩ := M.laws.foundation S (nonempty_set hx)
      exact ⟨z,hz,fun y hy yz => H y ((rel _ _ (inc _ hy) (inc _ hz)).mp yz) hy⟩
  have tr (x y z : M.obj) (hx : M.mem x C) (hy : M.mem y C) (hz : M.mem z C)
      (xy : M.atPair r x y) (yz : M.atPair r y z) : M.atPair r x z :=
    (rel _ _ hx hz).mpr (M.omega_ord.2.1 _ (cω z hz) _ ((rel _ _ hy hz).mp yz) _ ((rel _ _ hx hy).mp xy))
  obtain ⟨rank,R,ri,ro,rankRead⟩ := IU16410.CentralPool.FiniteAxes.finite_sorted lenω ceq order tr
  obtain ⟨cut,CF,_,CON,back⟩ := inverse R ri ro
  have recovery (i : M.obj) (ii : M.mem i len) : M.app rank (M.app cut i) = i := by
    obtain ⟨c,hc,e⟩ := ro i ii
    rw [← e,back _ hc]
  have cutOrder (i j : M.obj) (ii : M.mem i len) (jj : M.mem j len) :
      M.mem i j ↔ M.mem (M.app cut i) (M.app cut j) := by
    have u := (CF.2 _ ii).1
    have v := (CF.2 _ jj).1
    have rr := (rankRead _ _ u v).symm
    rw [recovery _ ii,recovery _ jj] at rr
    exact rr.trans (rel _ _ u v)
  obtain ⟨f,F⟩ := M.relate len A (push cut (M.env lo))
    (fun s => ∃ c, M.atPair (s 2) (s 0) c ∧ M.atPair (s 3) (s 1) c) (by sets16410)
  change M.Rel len A f (fun i t => ∃ c, M.atPair cut i c ∧ M.atPair lo t c) at F
  obtain ⟨FM,FR⟩ := F.map (fun i ii => by
    obtain ⟨_,t,ta,lp⟩ := (reads _).mp (CF.2 _ ii).1
    refine ⟨t,ta,⟨_,(CF.2 _ ii).2,lp⟩,?_⟩
    rintro u ua ⟨c,cp,lu⟩
    exact unique u t ua ta ((map_at T.loMap lu).trans
      ((map_at CF cp).symm.trans (map_at T.loMap lp).symm)))
  have readLo (i : M.obj) (ii : M.mem i len) : M.app lo (M.app f i) = M.app cut i := by
    obtain ⟨_,cp,lp⟩ := FR i ii
    exact (map_at T.loMap lp).trans (map_at CF cp).symm
  have onto : M.Onto f len A := by
    intro t ta
    have tN := ((onLevel _).mp ta).1
    have memC := (reads _).mpr ⟨(T.loMap.2 _ tN).1,t,ta,(T.loMap.2 _ tN).2⟩
    obtain ⟨i,ii,e⟩ := CON _ memC
    exact ⟨i,ii,unique _ _ (FM.2 _ ii).1 ta ((readLo i ii).trans e)⟩
  have order' (i j : M.obj) (ii : M.mem i len) (jj : M.mem j len) :
      M.mem i j ↔ M.mem (M.app lo (M.app f i)) (M.app lo (M.app f j)) := by
    rw [readLo i ii,readLo j jj]
    exact cutOrder i j ii jj
  refine ⟨len,A,f,lenω,onLevel,FM,onto,order',?_⟩
  intro i j ii jj ij
  have h := (onLevel _).mp (FM.2 _ ii).1
  have k := (onLevel _).mp (FM.2 _ jj).1
  exact peer_end_le_next_start hn T G h.1 k.1 (notRoot _ (FM.2 _ jj).1)
    (h.2.trans k.2.symm) ((order' _ _ ii jj).mp ij)

end IU16410.DouchaMixed

