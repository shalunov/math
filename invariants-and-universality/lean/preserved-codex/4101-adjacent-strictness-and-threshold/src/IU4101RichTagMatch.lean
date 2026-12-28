import IU4101RichBranches
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {A : WiringData M} {a W I F U D F' U' D' i j R : M.obj}


/-- A parent may carry arbitrary earlier data. The local label plus
the actual ancestral comparison is sufficient for a match. -/
def TagMatch (A : WiringData M) (R U U' i : M.obj) :=
  ∀ k l, Link R i k l ↔ rawPath i U k = rawPath i U' l ∧
    ∀ j, IU4102.succ j i → Parents A R i k l

def TwinAll (R i : M.obj) :=
  Twin (fun _ => True) (fun _ => True) (Link R i)

def Covers (U U' i : M.obj) := ∀ k : N M, ∃ l : N M, rawPath i U k = rawPath i U' l

theorem covers_physical (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (ii : i ∈ I) (cov : Covers F F' i) : Covers U U' i := by
  intro k
  obtain ⟨d,dx⟩ := (X.logical lay ii _).mp ⟨k,rfl⟩
  obtain ⟨e,ee⟩ := cov d
  obtain ⟨l,ll⟩ := (Y.logical lay ii _).mpr ⟨e,ee.symm.trans dx⟩
  exact ⟨l,ll.symm⟩

theorem Layout.no_parent (lay : Layout A a W) (k l : N M)
    (none : ¬ ∃ r m, PhysicalParent M.omega a A.L W i k.v r m) :
    ¬ ∃ r m, PhysicalParent M.omega a A.L W i l.v r m := by
  rintro ⟨r,m,n,q,_,_,_,_,⟨b,ba,nw,qw,sq,ni,qr⟩,_⟩
  obtain ⟨t,pt⟩ := physicalParentAtChild lay.H lay.hw lay.bank ba nw qw sq ni qr k.ok
  exact none ⟨r,t,pt⟩

theorem Layout.lift_fwd (lay : Layout A a W)
    (Y : Realized A a W I F' U' D') (ii : i ∈ I) (sj : IU4102.succ j i)
    (prev : ∀ r, r ∈ i → TwinAll R r) (k l : N M) :
    ∃ t, rawPath i U' t = rawPath i U' l ∧ Parents A R i k t := by
  classical
  have ia := Y.bound i ii
  by_cases par : ∃ r m, PhysicalParent M.omega a A.L W i k.v r m
  · obtain ⟨r,m,p⟩ := par
    have mw := (physicalParentTyped lay.H lay.hw lay.lad lay.bank sj p).2.2
    have ri := (sj r).mpr (physicalParentTyped lay.H lay.hw lay.lad lay.bank sj p).2.1
    obtain ⟨n,_,link⟩ := (prev r ri).1 ⟨m,mw⟩ trivial
    obtain ⟨_,_,_,_,_,_,stem,_⟩ := id p
    obtain ⟨t,q,e⟩ := Y.above lay ii stem l n
    exact ⟨t,e,lay.parents ia sj p q link⟩
  · exact ⟨l,rfl,lay.orphans ia sj par (lay.no_parent k l par)⟩

theorem Layout.lift_back (lay : Layout A a W)
    (X : Realized A a W I F U D) (ii : i ∈ I) (sj : IU4102.succ j i)
    (prev : ∀ r, r ∈ i → TwinAll R r) (k l : N M) :
    ∃ t, rawPath i U t = rawPath i U k ∧ Parents A R i t l := by
  classical
  have ia := X.bound i ii
  by_cases par : ∃ r m, PhysicalParent M.omega a A.L W i l.v r m
  · obtain ⟨r,m,p⟩ := par
    have mw := (physicalParentTyped lay.H lay.hw lay.lad lay.bank sj p).2.2
    have ri := (sj r).mpr (physicalParentTyped lay.H lay.hw lay.lad lay.bank sj p).2.1
    obtain ⟨n,_,link⟩ := (prev r ri).2 ⟨m,mw⟩ trivial
    obtain ⟨_,_,_,_,_,_,stem,_⟩ := id p
    obtain ⟨t,q,e⟩ := X.above lay ii stem k n
    exact ⟨t,e,lay.parents ia sj q p link⟩
  · exact ⟨k,rfl,lay.orphans ia sj (lay.no_parent l k par) par⟩

theorem twin_iff_covers (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (ii : i ∈ I) (prev : ∀ r, r ∈ i → TwinAll R r) (tag : TagMatch A R U U' i) :
    TwinAll R i ↔ Covers U U' i ∧ Covers U' U i := by
  classical
  constructor
  · intro twin
    exact ⟨fun k => by
      obtain ⟨l,_,link⟩ := twin.1 k trivial
      exact ⟨l,((tag k l).mp link).1⟩,fun l => by
      obtain ⟨k,_,link⟩ := twin.2 l trivial
      exact ⟨k,((tag k l).mp link).1.symm⟩⟩
  rintro ⟨fwd,back⟩
  by_cases sc : ∃ j, IU4102.succ j i
  · obtain ⟨j,sj⟩ := sc
    constructor
    · intro k _
      obtain ⟨l,e⟩ := fwd k
      obtain ⟨t,eq,par⟩ := lay.lift_fwd Y ii sj prev k l
      exact ⟨t,trivial,(tag k t).mpr ⟨e.trans eq.symm,fun _ _ => par⟩⟩
    · intro l _
      obtain ⟨k,e⟩ := back l
      obtain ⟨t,eq,par⟩ := lay.lift_back X ii sj prev k l
      exact ⟨t,trivial,(tag t l).mpr ⟨eq.trans e.symm,fun _ _ => par⟩⟩
  · constructor
    · intro k _
      obtain ⟨l,e⟩ := fwd k
      exact ⟨l,trivial,(tag k l).mpr ⟨e,fun j sj => (sc ⟨j,sj⟩).elim⟩⟩
    · intro l _
      obtain ⟨k,e⟩ := back l
      exact ⟨k,trivial,(tag k l).mpr ⟨e.symm,fun j sj => (sc ⟨j,sj⟩).elim⟩⟩

end IU4101Rich
