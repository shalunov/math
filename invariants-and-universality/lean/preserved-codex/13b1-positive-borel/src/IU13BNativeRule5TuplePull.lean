import IU13BNativeRule5AssignmentIso

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/- Port of UpperRankTuplePull at e6547f07c0a1db313632dc46dc61242e8cc46272.
The isolated Rule 5 layer uses push_map for internal composition
and ZFCModel.map_ext for extensional equality. -/
variable {M : ZFCModel.{0}} {n U Y S T c p D E F : M.obj}

def TuplePull (M : ZFCModel.{0}) (S p D E : M.obj) :=
  M.sub D S ∧ ∀ s t, M.mem s S → M.atPair p s t → (M.mem s D ↔ M.mem t E)

theorem TuplePull.read (u : TuplePull M S p D E) (pm : M.Map p S T)
    (s : M.obj) (hs : M.mem s S) : M.mem s D ↔ M.mem (M.app p s) E :=
  u.2 _ _ hs (pm.2 _ hs).2

theorem TuplePull.unique (f : TuplePull M S p D E) (g : TuplePull M S p F E)
    (pm : M.Map p S T) : D = F := by
  apply M.laws.ext
  intro t
  exact ⟨fun h => ((g.read pm _ (f.1 _ h)).mpr ((f.read pm _ (f.1 _ h)).mp h)),
    fun h => ((f.read pm _ (g.1 _ h)).mpr ((g.read pm _ (g.1 _ h)).mp h))⟩

theorem actual_tuple_pull (pm : M.Map p S T) (E : M.obj) : ∃ D, TuplePull M S p D E := by
  obtain ⟨D,d⟩ := M.cut S (push p (M.env E))
    (fun s => ∃ t, M.atPair (s 1) (s 0) t ∧ M.mem t (s 2)) (by sets16410)
  change ∀ s, M.mem s D ↔ M.mem s S ∧ ∃ t, M.atPair p s t ∧ M.mem t E at d
  refine ⟨D,fun s hs => (d _).mp hs |>.1,fun s t hs st => ?_⟩
  constructor
  · intro h
    obtain ⟨_,t',p',pE⟩ := (d _).mp h
    exact ((map_at pm p').symm.trans (map_at pm st)) ▸ pE
  · intro h
    exact (d _).mpr ⟨hs,_,st,h⟩

/-- Pull the actual atomic comparison through the bijection of genuine
modeled tuples, in both membership and equality cases. -/
theorem TuplePull.atom_down (im : AssignmentIso M n S T c p)
    (cs : codes M n U S) (ci : M.InjOn c U)
    (iso : ∀ x y, M.mem x U → M.mem y U → (M.mem (M.app c x) (M.app c y) ↔ M.mem x y))
    {i j D E : M.obj} {b : Prop} (hi : M.mem i n) (hj : M.mem j n)
    (pD : TuplePull M S p D E) (atomE : atom M T E i j b) :
    atom M S D i j b := by
  intro s
  constructor
  · intro sd
    have ss := pD.1 _ sd
    have z := ((atomE _).mp ((pD.read im.map _ ss).mp sd)).2
    exact ⟨ss,(im.atom_read cs ci ss hi hj iso b).mp z⟩
  · rintro ⟨ss,z⟩
    exact (pD.read im.map _ ss).mpr ((atomE _).mpr
      ⟨(im.map.2 _ ss).1,(im.atom_read cs ci ss hi hj iso b).mpr z⟩)

theorem TuplePull.minus_down {D E P Q : M.obj}
    (pm : M.Map p S T) (d : TuplePull M S p D E) (pq : TuplePull M S p P Q)
    (m : minus M T E Q) : minus M S D P := by
  intro s
  constructor
  · intro sp
    have hs := pq.1 _ sp
    have n := ((m _).mp ((pq.read pm _ hs).mp sp)).2
    exact ⟨hs,fun sd => n ((d.read pm _ hs).mp sd)⟩
  · rintro ⟨hs,n⟩
    exact (pq.read pm _ hs).mpr ((m _).mpr ⟨(pm.2 _ hs).1,fun se => n ((d.read pm _ hs).mpr se)⟩)

theorem TuplePull.meet_down {D E P Q L R : M.obj}
    (pm : M.Map p S T) (d : TuplePull M S p D E) (pq : TuplePull M S p P Q)
    (lr : TuplePull M S p L R) (m : meet M E Q R) : meet M D P L := by
  intro s
  constructor
  · intro sl
    have ss := lr.1 _ sl
    obtain ⟨a,b⟩ := (m _).mp ((lr.read pm _ ss).mp sl)
    exact ⟨(d.read pm _ ss).mpr a,(pq.read pm _ ss).mpr b⟩
  · rintro ⟨sd,sp⟩
    have ss := d.1 _ sd
    exact (lr.read pm _ ss).mpr ((m _).mpr
      ⟨(d.read pm _ ss).mp sd,(pq.read pm _ ss).mp sp⟩)

theorem TuplePull.project_down (im : AssignmentIso M n S T c p)
    (cs : codes M n U S) (ct : codes M n Y T) (ci : M.InjOn c U)
    {i D E P Q : M.obj} (d : TuplePull M S p D E)
    (es : M.sub E T) (pq : TuplePull M S p P Q)
    (proj : project M n Y E i Q) : project M n U D i P := by
  intro s
  constructor
  · intro sp
    have ss := pq.1 _ sp
    obtain ⟨t,te,rel⟩ := (proj _).mp ((pq.read im.map _ ss).mp sp)
    obtain ⟨u,us,p⟩ := im.onto _ (es _ te)
    have hu : M.mem u D := (d.read im.map _ us).mpr (p.symm ▸ te)
    have pc := im.column_iff (i := i) cs ct ci ss us
    exact ⟨u,hu,pc.mpr (p.symm ▸ rel)⟩
  · rintro ⟨u,ud,rel⟩
    have ss := (cs _).mpr rel.1
    have us := d.1 _ ud
    have x : M.mem (M.app p u) E := (d.read im.map _ us).mp ud
    exact (pq.read im.map _ ss).mpr ((proj _).mpr ⟨_,x,(im.column_iff (i := i) cs ct ci ss us).mp rel⟩)
end IU13B1.RankClock.Rule5
