import TierProjection1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {a b c I F H : ZFSet.{u}}

def TierJoin (M c b I F : ZFSet.{u}) :=
  pair (AllRows M c I F) (AllPoints M c b I F)

include B in
theorem RowFamily.join {K S} (f : RowFamily M c b K I F) (v : StepBound M S K)
    (t : Ranked M c) (w : Ranked M b) (k : Below M I S) :
    Row M c b K (TierJoin M c b I F) ∧
    ∀ p ∈ I, ∀ d ∈ M, ∀ r ∈ M, AtTier M F p d r → RowLe M b (TierJoin M c b I F) (pair d r) := by
  have x := f.rows_in B t.1
  have y := f.points_in B t.1 w.1
  exact ⟨⟨_,x,_,y,rfl,f.tier B v t w k⟩,fun p i d dm r rm z =>
    ⟨_,x,_,y,d,dm,r,rm,rfl,rfl,f.locks B i dm rm z⟩⟩

theorem agree_pair {D R E T : ZFSet.{u}} (u : AgreeTiers M (pair D R) (pair E T)) :
    T ⊆ R := by
  obtain ⟨_,_,_,_,⟨_,_,a⟩,⟨_,_,b⟩,e⟩ := u
  exact (pair_inj.mp b).2.symm ▸ (pair_inj.mp a).2.symm ▸ e

include B in
theorem block_fusion (v : StepBound M omega a) (w : StepBound M a b) (t : Ranked M c)
    (h : IsLocked M c b a P) (g : DirectedIn P I) (k : Below M I omega) :
    ∃ z : P.Conditions, ∀ p ∈ I, pair z.val p ∈ P.orderCode := by
  have r := (w.square B).rank w.mem (B.idBound w.mem)
  obtain ⟨F,f,left⟩ := project_tier B h g true t.1 w.mem w.mem (by
    intro p m
    obtain ⟨x,y,rfl,u,l,_⟩ := (h.cond _).mp (g.sub m)
    exact ⟨x,⟨y,row_in B.space l,rfl⟩,u⟩)
  obtain ⟨H,j,right⟩ := project_tier B h g false t.1 w.mem v.mem (by
    intro p m
    obtain ⟨x,y,rfl,u,l,_⟩ := (h.cond _).mp (g.sub m)
    exact ⟨y,⟨x,row_in B.space u,rfl⟩,l⟩)
  have eq {p d s e u} (x : AtTier M F p d s) (y : AtTier M H p e u) :
      p = pair (pair d s) (pair e u) := by
    obtain ⟨a,_,l⟩ := left _ _ _ x
    obtain ⟨b,_,m⟩ := right _ _ _ y
    exact l.trans (pair_inj.mpr ⟨rfl,(pair_inj.mp (l.symm.trans m)).2⟩)
  obtain ⟨x,e⟩ := f.join B w t r (B.compose g.mem v.mem k (w.base.omega_le B))
  obtain ⟨y,u⟩ := j.join B v t r k
  have agree : AgreeTiers M (TierJoin M c b I F) (TierJoin M c b I H) := by
    refine ⟨_,f.points_in B t.1 w.mem,_,j.points_in B t.1 w.mem,
      ⟨_,f.rows_in B t.1,rfl⟩,⟨_,j.rows_in B t.1,rfl⟩,?_⟩
    intro z a
    unfold AllPoints relation at a
    obtain ⟨_,i,l,q,b,rfl,p,_,m,d,_,s,_,a,b'⟩ := mem_sep.mp a
    obtain ⟨D,dm,R,rm,z,_⟩ := f.total p m
    obtain ⟨g',h',k,_,_,l⟩ := (h.cond _).mp (g.sub m)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (k.symm.trans (eq z a))
    exact (f.includes B m dm rm z).2 (agree_pair l b')
  have l := (h.cond _).mpr (show Block M c b a (pair (TierJoin M c b I F)
    (TierJoin M c b I H)) from ⟨_,_,rfl,x,y,agree⟩)
  refine ⟨⟨_,l⟩,fun p i => (h.order ⟨_,l⟩ ⟨_,g.sub i⟩).mpr ?_⟩
  obtain ⟨D,dm,R,rm,q,_⟩ := f.total p i
  obtain ⟨E,em,T,tm,s,_⟩ := j.total p i
  exact ⟨_,row_in B.space x,_,row_in B.space y,_,B.space.pairing dm rm,
    _,B.space.pairing em tm,rfl,eq q s,e p i D dm R rm q,u p i E em T tm s⟩

end IU1634.Internal
