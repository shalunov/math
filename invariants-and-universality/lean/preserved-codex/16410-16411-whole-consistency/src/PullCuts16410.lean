import SignedHom16410

/-! Pulling back *all* rational tests along an internal homomorphism.
The resulting diagram contains no malformed pairs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U G : GroupCode M} {f t d : M.obj}

def ExactDomain (U : GroupCode M) (e : M.obj) : Prop :=
  ∀ z, M.mem z e → ∃ x y, M.mem x U.carrier ∧ M.mem y U.carrier ∧
    ∃ q : Radius M, z = M.ordered (M.ordered x y) (M.ordered q.num q.den)

theorem pull_graph (d : M.obj) (F : M.Map f U.carrier G.carrier) :
    ∃ e, ExactDomain U e ∧ ∀ x y, M.mem x U.carrier → M.mem y U.carrier →
      ∀ q : Radius M, q.small e x y ↔ q.small d (M.app f x) (M.app f y) := by
  obtain ⟨P,p⟩ := M.cartesian U.carrier U.carrier
  obtain ⟨Q,hQ⟩ := M.cartesian M.omega M.omega
  obtain ⟨W,hW⟩ := M.cartesian P Q
  obtain ⟨e,h⟩ := M.cut W (push f (push d (push M.omega (M.env M.empty))))
    (fun s => ∃ u r x y a b i j, s 0 = M.ordered u r ∧ u = M.ordered x y ∧ r = M.ordered i j ∧
      IsRadius M (s 3) (s 4) i j ∧ M.atPair (s 1) x a ∧ M.atPair (s 1) y b ∧ CutTest M (s 2) a b i j)
    (by unfold IsRadius CutTest; sets16410)
  change ∀ z, M.mem z e ↔ M.mem z W ∧ ∃ u r x y a b i j,
    z = M.ordered u r ∧ u = M.ordered x y ∧ r = M.ordered i j ∧
    IsRadius M M.omega M.empty i j ∧ M.atPair f x a ∧ M.atPair f y b ∧ CutTest M d a b i j at h
  refine ⟨e,?_,?_⟩
  · intro z hz
    obtain ⟨_,u,r,x,y,a,b,i,j,rfl,rfl,rfl,v,xh,yh,_⟩ := (h z).mp hz
    exact ⟨x,y,(pair_domain F xh).1,(pair_domain F yh).1,actual_radius v,rfl⟩
  intro x y hx hy q
  have hp := (p _).mpr ⟨x,y,hx,hy,rfl⟩
  have hr := (hQ _).mpr ⟨_,_,q.numNat,q.denNat,rfl⟩
  change M.mem (M.ordered (M.ordered x y) (M.ordered q.num q.den)) e ↔ _
  rw [h]
  constructor
  · rintro ⟨_,u,r,x',y',a,b,i,j,ur,xy,ij,_,xa,yb,c⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj ur
    obtain ⟨rfl,rfl⟩ := ordered_inj xy
    obtain ⟨rfl,rfl⟩ := ordered_inj ij
    rw [map_at F xa,map_at F yb]
    exact (cut_test_iff q _ _ _).mp c
  · exact fun c => ⟨(hW _).mpr ⟨_,_,hp,hr,rfl⟩,_,_,_,_,_,_,_,_,rfl,rfl,rfl,
      radius_valid q,(F.2 _ hx).2,(F.2 _ hy).2,(cut_test_iff q _ _ _).mpr c⟩

theorem pull_cuts (D : MetricCuts G d) (F : Hom U G f) :
    ∃ e, ExactDomain U e ∧ MetricCuts U e ∧ ∀ x y, M.mem x U.carrier → M.mem y U.carrier →
      ∀ q : Radius M, q.small e x y ↔ q.small d (M.app f x) (M.app f y) := by
  obtain ⟨e,typed,p⟩ := pull_graph (U := U) (G := G) d F.1
  have a {x} (hx : M.mem x U.carrier) := (F.1.2 _ hx).1
  refine ⟨e,typed,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,p⟩
  · intro x y hx hy
    obtain ⟨q,h⟩ := D.finite _ _ (a hx) (a hy)
    exact ⟨q,(p _ _ hx hy q).mpr h⟩
  · exact fun x y hx hy q r le h => (p _ _ hx hy r).mpr
      (D.upper _ _ (a hx) (a hy) q r le ((p _ _ hx hy q).mp h))
  · intro x y hx hy q h
    obtain ⟨r,l,n,c⟩ := D.rounded _ _ (a hx) (a hy) q ((p _ _ hx hy q).mp h)
    exact ⟨r,l,n,(p _ _ hx hy r).mpr c⟩
  · exact fun x hx q => (p _ _ hx hx q).mpr (D.diag _ (a hx) q)
  · exact fun x y hx hy q h => (p _ _ hy hx q).mpr
      (D.symm _ _ (a hx) (a hy) q ((p _ _ hx hy q).mp h))
  · exact fun x y z hx hy hz q r s sum u v => (p _ _ hx hz s).mpr
      (D.triangle _ _ _ (a hx) (a hy) (a hz) q r s sum ((p _ _ hx hy q).mp u) ((p _ _ hy hz r).mp v))
  · intro w x y hw hx hy q
    rw [p _ _ hx hy,p _ _ (product_mem U hw hx) (product_mem U hw hy),
      F.2.2 _ _ hw hx,F.2.2 _ _ hw hy]
    exact D.left _ _ _ (a hw) (a hx) (a hy) q
  · intro w x y hw hx hy q
    rw [p _ _ hx hy,p _ _ (product_mem U hx hw) (product_mem U hy hw),
      F.2.2 _ _ hx hw,F.2.2 _ _ hy hw]
    exact D.right _ _ _ (a hw) (a hx) (a hy) q

theorem pull_bimetric (D : BiMetric G t d) (F : Hom U G f) :
    ∃ e, ExactDomain U e ∧ MetricCuts U e ∧ ∀ x y, M.mem x U.carrier → M.mem y U.carrier →
      (∀ q : Radius M, q.small e x y ↔ q.small d (M.app f x) (M.app f y)) ∧
      ((∀ q : Radius M, q.small e x y) ↔ M.app f x = M.app f y) := by
  obtain ⟨e,v,m,p⟩ := pull_cuts (metric_cuts_of_raw (raw_of_bimetric D).1) F
  refine ⟨e,v,m,fun x y hx hy => ⟨p _ _ hx hy,?_,?_⟩⟩
  · intro all
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,r,_,no⟩ := D.separates _ _ (F.1.2 _ hx).1 (F.1.2 _ hy).1 ne
    exact no ((p _ _ hx hy r).mp (all r))
  intro eq q
  rw [p _ _ hx hy,eq]
  exact D.diag _ (F.1.2 _ hy).1 _
end IU16410.DouchaMixed
