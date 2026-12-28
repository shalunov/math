import IU4101RichChart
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


theorem Layout.on_ladder (lay : Layout A a W) (ia : i ∈ a)
    (li : IU4102.lim i) (n : N M) : IU4102.rel A.L i n.v (rung A.L i n) := by
  obtain ⟨r,nr⟩ := (lay.space.omegaSlots i ia li n.v).mpr n.ok
  rw [rung_read lay.lad nr]
  exact nr

theorem Layout.branch_slot (lay : Layout A a W) {p : M.obj}
    (ia : i ∈ a) (li : IU4102.lim i) (pm : maps p M.omega M.omega) (n : N M) :
    ∃ k : N M, Branch A i p n k := by
  have nr := lay.on_ladder ia li n
  obtain ⟨ell,ew,sn⟩ := lay.hw.1.2 n.v n.ok
  obtain ⟨b,rb,bg,_,_⟩ := lay.bank.slots i n.v _ ell ia nr sn
  obtain ⟨t,pt⟩ := pastExists lay.H p ell
  have tm := pastMaps pm ((omegaOrd lay.H lay.hw).1 ell ew) pt
  obtain ⟨k,tk⟩ := total bg tm
  exact ⟨⟨k,(typed bg tk).2⟩,(lay.branch i p ia li pm n _).mpr
    ⟨t,b,nr,⟨ell,ew,sn,pt⟩,rb,tk⟩⟩

/-- Reading the chart branch through the physical word recovers the
actual, varying ground coordinate carried by the prescribed path. -/
theorem Realized.coordinate (X : Realized A a W I F U D) (lay : Layout A a W)
    (ii : i ∈ I) (li : IU4102.lim i) {k n d : N M}
    (branch : Branch A i (rawPath i D k) n d) :
    IU4102.val (rawPath i U k) n.v (rawPath (rung A.L i n) U d) := by
  have ia := X.bound i ii
  obtain ⟨_,path⟩ := X.path ii li k
  obtain ⟨t,e,nr,⟨ell,_,sn,pt⟩,re,td⟩ :=
    (lay.branch i _ ia li path.1 n d).mp branch
  obtain ⟨c,nc⟩ := total path.1 n.ok
  obtain ⟨_,r,g,x,nr',rg,nx,hit⟩ := (path.2 n.v c).mp nc
  have er := ladderRankUnique lay.lad nr' nr
  subst r
  have ri := ladderRankBelow lay.lad nr
  obtain ⟨u,ru⟩ := total X.tab.1 (X.ordI.1 i ii _ ri)
  have dx := physical_table_last lay.space lay.bank X.fg X.tab rg ru ia nr re d.ok td
    ((valPast pt).mpr ⟨succMem sn,nc⟩) hit.2.1
  rw [X.read_label d ru dx]
  exact nx

theorem Realized.logical (X : Realized A a W I F U D) (lay : Layout A a W)
    (ii : i ∈ I) (x : M.obj) :
    (∃ k : N M, rawPath i U k = x) ↔ ∃ d : N M, rawPath i F d = x := by
  have fi := legal_read_old X.fg ii
  have ui := legal_read_old X.tab.1 ii
  obtain ⟨K,fm⟩ := X.streams i _ fi
  have um := physical_table_maps X.fg X.tab fi ui fm
  have both := physical_table_value (x := x) lay.H lay.hw lay.lad lay.space lay.bank
    X.fg X.tab fi ui fm
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨d,dx⟩ := both.mp ⟨k.v,X.label ii k⟩
    exact ⟨⟨d,(typed fm dx).1⟩,read_old fm dx⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨k,kx⟩ := both.mpr ⟨d.v,legal_read_old fm d.ok⟩
    exact ⟨⟨k,(typed um kx).1⟩,read_old um kx⟩

theorem Realized.above (X : Realized A a W I F U D) (lay : Layout A a W)
    (ii : i ∈ I) {r n q : M.obj} (stem : ParentStem M.omega a A.L i r n q)
    (k m : N M) :
    ∃ l : N M, PhysicalParent M.omega a A.L W i l.v r m.v ∧ rawPath i U l = rawPath i U k := by
  have fi := legal_read_old X.fg ii
  have ui := legal_read_old X.tab.1 ii
  obtain ⟨K,fm⟩ := X.streams i _ fi
  obtain ⟨d,dx⟩ := physical_table_range X.fg X.tab fi ui (X.label ii k)
  obtain ⟨l,lw,par,lx⟩ := physical_table_child lay.H lay.hw lay.space lay.bank
    X.fg X.tab fi ui stem m.ok (typed fm dx).1 dx
  exact ⟨⟨l,lw⟩,par,X.read_label _ ui lx⟩

def Parents (A : WiringData M) (R i : M.obj) (k l : N M) :=
  ∀ r, r ∈ i → Twin (Ancestry A i k r) (Ancestry A i l r) (Link R r)

theorem Layout.parents (lay : Layout A a W) (ia : i ∈ a)
    (sj : IU4102.succ j i) {r : M.obj} {k l m n : N M}
    (p : PhysicalParent M.omega a A.L W i k.v r m.v)
    (q : PhysicalParent M.omega a A.L W i l.v r n.v)
    (link : Link R r m n) : Parents A R i k l := by
  intro b bi
  constructor
  · intro t kt
    obtain ⟨rfl,te⟩ := physicalParentUnique lay.H lay.hw lay.lad lay.space lay.bank
      ((lay.parent i j b ia sj bi k t).mp kt) p
    exact ⟨n,(lay.parent i j _ ia sj bi l n).mpr q,(N.ext te).symm ▸ link⟩
  · intro t lt
    obtain ⟨rfl,te⟩ := physicalParentUnique lay.H lay.hw lay.lad lay.space lay.bank
      ((lay.parent i j b ia sj bi l t).mp lt) q
    exact ⟨m,(lay.parent i j _ ia sj bi k m).mpr p,(N.ext te).symm ▸ link⟩

theorem Layout.orphans (lay : Layout A a W) (ia : i ∈ a)
    (sj : IU4102.succ j i) {k l : N M}
    (no : ¬ ∃ r m, PhysicalParent M.omega a A.L W i k.v r m)
    (no' : ¬ ∃ r m, PhysicalParent M.omega a A.L W i l.v r m) :
    Parents A R i k l := by
  intro b bi
  exact ⟨fun m h => (no ⟨b,m.v,(lay.parent i j b ia sj bi k m).mp h⟩).elim,
    fun m h => (no' ⟨b,m.v,(lay.parent i j b ia sj bi l m).mp h⟩).elim⟩

end IU4101Rich
