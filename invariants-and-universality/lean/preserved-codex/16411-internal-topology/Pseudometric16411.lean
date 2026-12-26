import Roster16411

/-! Rational upper cuts of an internal invariant pseudometric, using
the same tests as IU16410.BiMetric. The quotient construction and its
first-countability proof do not need a metric producer. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G H : GroupCode M} {s t d f : M.obj}

structure Pseudometric (G : GroupCode M) (s d : M.obj) : Prop where
  finite : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∃ q : Radius M, q.small d x y
  upper : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q r : Radius M, q.le r → q.small d x y → r.small d x y
  rounded : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → ∃ r : Radius M, r.le q ∧ ¬q.le r ∧ r.small d x y
  diag : ∀ x, M.mem x G.carrier → ∀ q : Radius M, q.small d x x
  symm : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → q.small d y x
  triangle : ∀ x y z, M.mem x G.carrier → M.mem y G.carrier → M.mem z G.carrier →
    ∀ q r w : Radius M, q.sum r w → q.small d x y → r.small d y z → w.small d x z
  left : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod a x) (G.prod a y)
  right : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod x a) (G.prod y a)
  balls : ∀ x, M.mem x G.carrier → ∀ q : Radius M, ∃ U, M.mem U s ∧
    ∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y

theorem pullback (hs : GroupTopology G s) (hf : Hom G H f) (co : ContinuousOn M G.carrier s t f)
    (hd : BiMetric H t d) :
    ∃ D, Pseudometric G s D ∧
      (∀ x y, M.mem x G.carrier → M.mem y G.carrier →
        ∀ q : Radius M, q.small D x y ↔ q.small d (M.app f x) (M.app f y)) ∧
      (∀ x y, M.mem x G.carrier → M.mem y G.carrier →
        ((∀ q : Radius M, q.small D x y) ↔ M.app f x = M.app f y)) := by
  obtain ⟨A,a⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨B,b⟩ := M.cartesian M.omega M.omega
  obtain ⟨D,v⟩ := M.relate A B (push f (M.env d))
    (fun h => ∃ x y z w p, h 0 = M.ordered x y ∧ M.atPair (h 2) x z ∧
      M.atPair (h 2) y w ∧ p = M.ordered z w ∧ M.atPair (h 3) p (h 1)) (by sets16410)
  change M.Rel A B D (fun c r => ∃ x y z w p, c = M.ordered x y ∧ M.atPair f x z ∧
    M.atPair f y w ∧ p = M.ordered z w ∧ M.atPair d p r) at v
  have img {x} (hx : M.mem x G.carrier) := (hf.1.2 _ hx).1
  have eq {x y} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (q : Radius M) :
      q.small D x y ↔ q.small d (M.app f x) (M.app f y) := by
    unfold Radius.small
    rw [v.2 _ _ ((a _).mpr ⟨x,y,hx,hy,rfl⟩) ((b _).mpr ⟨_,_,q.numNat,q.denNat,rfl⟩)]
    constructor
    · rintro ⟨l,j,z,w,p,e,r,t,rfl,k⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      rw [map_at hf.1 r,map_at hf.1 t]
      exact k
    · exact fun k => ⟨x,y,_,_,_,rfl,(hf.1.2 _ hx).2,(hf.1.2 _ hy).2,rfl,k⟩
  refine ⟨D,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,fun _ _ => eq,?_⟩
  · intro x y hx hy
    obtain ⟨q,hq⟩ := hd.finite _ _ (img hx) (img hy)
    exact ⟨q,(eq hx hy _).mpr hq⟩
  · intro x y hx hy q r le e
    exact (eq hx hy r).mpr (hd.upper _ _ (img hx) (img hy) q r le ((eq hx hy q).mp e))
  · intro x y hx hy q e
    obtain ⟨r,p,z,w⟩ := hd.rounded _ _ (img hx) (img hy) q ((eq hx hy q).mp e)
    exact ⟨r,p,z,(eq hx hy r).mpr w⟩
  · exact fun _ hx q => (eq hx hx q).mpr (hd.diag _ (img hx) q)
  · exact fun _ _ hx hy q e => (eq hy hx q).mpr (hd.symm _ _ (img hx) (img hy) q ((eq hx hy q).mp e))
  · intro x y z hx hy hz q r w add p k
    exact (eq hx hz w).mpr (hd.triangle _ _ _ (img hx) (img hy) (img hz) q r w add
      ((eq hx hy q).mp p) ((eq hy hz r).mp k))
  · intro g x y hg hx hy q
    rw [eq hx hy,eq (closed G hg hx) (closed G hg hy),hf.2.2 g x hg hx,hf.2.2 g y hg hy]
    exact hd.left _ _ _ (img hg) (img hx) (img hy) q
  · intro g x y hg hx hy q
    rw [eq hx hy,eq (closed G hx hg) (closed G hy hg),hf.2.2 x g hx hg,hf.2.2 y g hy hg]
    exact hd.right _ _ _ (img hg) (img hx) (img hy) q
  · intro x hx q
    obtain ⟨V,o,_,c⟩ := hd.openBall q (img hx)
    obtain ⟨U,k⟩ := M.cut G.carrier (push f (M.env V))
      (fun a => Visits M (a 1) (a 0) (a 2)) (by unfold Visits; sets16410)
    have l (y) : M.mem y U ↔ M.mem y G.carrier ∧ M.mem (M.app f y) V :=
      (k y).trans (and_congr_right fun hy => visits hf.1 hy)
    refine ⟨U,locally_open hs ?_,?_⟩
    · intro y h
      obtain ⟨hy,p⟩ := (l _).mp h
      obtain ⟨W,w,e,j⟩ := co V o y hy p
      exact ⟨W,w,e,fun _ z => (l _).mpr ⟨hs.subsets _ w _ z,j _ z⟩⟩
    · exact fun y => (l y).trans (and_congr_right fun hy =>
        (c _).trans ((and_iff_right (img hy)).trans (eq hx hy q).symm))
  · intro x y hx hy
    constructor
    · intro h
      by_contra ne
      obtain ⟨_,r,_,n⟩ := hd.separates _ _ (img hx) (img hy) ne
      exact n ((eq hx hy r).mp (h r))
    · intro e q
      rw [eq hx hy,e]
      exact hd.diag _ (img hy) q

/-- With the owner's internal metrization input, actual rational cuts on
the original group give arbitrarily small invariant pseudometric balls. -/
theorem pseudometric_refinement (met : ∀ L : GroupCode M, ∀ v, MetrizableSIN L v →
    ∃ d, BiMetric L v d) (h : HausdorffSIN G s) (w : WeightLE G s M.K) :
    ∀ U, M.mem U s → M.mem G.id U →
      ∃ D, Pseudometric G s D ∧ ∃ r : Radius M, ∀ x, M.mem x G.carrier →
        r.small D G.id x → M.mem x U := by
  obtain ⟨L,_,_,k⟩ := factors M G s h w
  intro U v p
  obtain ⟨i,_,t,f,V,hm,_,hf,co,o,e,b⟩ := k U v p
  obtain ⟨d,hd⟩ := met _ _ hm
  obtain ⟨D,l,r,_⟩ := pullback h.toGroupTopology hf co hd
  obtain ⟨z,q⟩ := hd.basis _ (L.entry i).unit_mem _ o e
  refine ⟨D,l,z,?_⟩
  intro x hx a
  have d' := (r _ _ G.unit_mem hx z).mp a
  rw [hf.2.1] at d'
  exact b _ hx (q _ (hf.1.2 _ hx).1 d')

end IU16411.Top
