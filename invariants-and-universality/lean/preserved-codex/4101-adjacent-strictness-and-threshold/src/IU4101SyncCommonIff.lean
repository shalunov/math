import IU4101SyncCommonActual
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Chart IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {p : Real M} {b c T A₀ L O g : M.obj}
variable {s : Setting M} {π : PresentationIn s p b c T A₀ L O}
variable {W Slots A d P G Q J B B' U U' R At N Z R' At' N' Z' H S S' e
  D E X Y r F V' r' F' V'' V₀ K p₀ q₀ z₀ f ranks : (inner p).obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Any starting rectangle has a common output name exactly when
    its two ground top subsets are equal. -/
theorem actual_common_iff {α : WiringData (inner p)}
    {Banks Left Right : (inner p).obj} (chart : FixedTarget s c T)
    (lay : IU4101Rich.Layout α π.H.a W) (lad : α.L = π.H.L)
    (sc : IU4102.succ π.c₀ π.b₀) (rk : Ranks α π.H.a π.X ranks)
    (inside : ReductionIn s π (g := g) f ranks)
    (idx : Index π.b₀ e)
    (sys : System (inner p).omega π.b₀ π.H.L B Slots A d U P G)
    (sys' : System (inner p).omega π.b₀ π.H.L B' Slots A d U' Q J)
    (cut : CutBank π.c₀ π.b₀ H S B) (cut' : CutBank π.c₀ π.b₀ H S' B')
    (v : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
      π.X π.B π.edges π.labels R At N Z)
    (v' : Readout (inner p).omega π.H.a π.b₀ π.H.L W B' Slots Q J
      π.X π.B π.edges π.labels R' At' N' Z')
    (tree : Tree (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega Banks)
    (l : Side (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega Banks
      P G (observations P π.outputs Z) Left)
    (m : Side (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega Banks
      Q J (observations Q π.outputs Z') Right)
    (sq : Square P Q G J V₀ K) (pp : p₀ ∈ P) (qq : q₀ ∈ Q) :
    Common Left Right π.c₀ (origin (inner p)).v (origin (inner p)).v p₀ q₀ ↔ S = S' := by
  have witness := fun (r t : (inner p).obj) (rp : r ∈ P) (tq : t ∈ Q) =>
    actual_common chart lay lad sc rk inside idx sys sys' cut cut' v v' tree l m sq rp tq
  constructor
  · intro c₀
    apply IU4103.ext (inner_zf p)
    intro x
    constructor
    · intro xs
      apply Classical.byContradiction
      intro nx
      obtain ⟨r,rp,pr,deny⟩ := distinguish (a := π.H.a) (W := W) sys sys'
        cut.top cut'.top xs nx pp
      obtain ⟨X,Y,_,_,_,_,_,_,_,_,_,rx,_,qy,u,t,eq,_⟩ := witness r q₀ rp qq
      exact deny X Y _ _ _ _ _ _ _ _ rx u t
        (eq.mp ⟨r,q₀,rx,qy,c₀.down l m ⟨rp,pr⟩ (Cone.top m.frame qq)⟩)
    · intro xs
      apply Classical.byContradiction
      intro nx
      obtain ⟨t,tq,qt,deny⟩ := distinguish (a := π.H.a) (W := W) sys' sys
        cut'.top cut.top xs nx qq
      obtain ⟨X,Y,_,_,_,_,_,_,_,_,_,px,_,ty,u,v'',eq,_⟩ := witness p₀ t pp tq
      have same := eq.mp ⟨p₀,t,px,ty,c₀.down l m (Cone.top l.frame pp) ⟨tq,qt⟩⟩
      exact deny Y X _ _ _ _ _ _ _ _ ty v'' u (fun h f ch cf z => (same f h cf ch z).symm)
  intro same
  apply Classical.byContradiction
  intro no
  have ca := subOfLe π.H.ord π.level _ π.below
  obtain ⟨r,t,pr,qt,off⟩ := regular (inner_zf p) tree l m π.c₀ ca _ _ p₀ q₀
    (origin (inner p)).ok (origin (inner p)).ok pp qq no
  obtain ⟨_,_,_,_,_,_,_,_,_,_,xf,rx,yf,ty,_,_,_,yes⟩ := witness r t pr.1 qt.1
  exact off.excludes l m xf yf rx ty (yes same)

end IU4101Sync
