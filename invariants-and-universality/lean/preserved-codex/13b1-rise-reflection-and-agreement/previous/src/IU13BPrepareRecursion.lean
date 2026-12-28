import IU13BPrepareOrder

namespace IU13B1.Prepare
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Line.Lz IU13B1.Large
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U Y H V F B I W K Z i j n f d p q x y a b : M.obj}
set_option maxHeartbeats 1300000

/-! Countable recursion through an internally indexed family of dense sets.
The carrier and the clock are objects of the same membership model. -/
def Next (M : ZFCModel.{0}) (E D u v : M.obj) :=
  ∃ i p j q, u = M.ordered i p ∧ v = M.ordered j q ∧ j = M.succ i ∧
    M.atPair E q p ∧ M.atPair D i q

def DenseRows (_L : Presentation P) (D : M.obj) :=
  ∀ i, M.mem i M.omega → ∀ p, P.valid p → ∃ q, Refines P q p ∧ M.atPair D i q

theorem step_map (pr : M.Product M.omega L.carrier S) (d : DenseRows L D) :
    ∃ f, M.Map f S S ∧ ∀ u, M.mem u S → Next M L.edges D u (M.app f u) := by
  obtain ⟨R,r⟩ := M.relate S S (push L.edges (M.env D))
    (fun s => Next M (s 2) (s 3) (s 0) (s 1)) (by unfold Next; sets16410)
  apply select r
  intro u h
  obtain ⟨i,p,hi,hp,rfl⟩ := (pr _).mp h
  obtain ⟨q,l,t⟩ := d i hi p ((L.valid _).mp hp)
  exact ⟨_,(pr _).mpr ⟨_,q,M.laws.infinity.1.2 _ hi,(L.valid _).mpr l.1,rfl⟩,
    i,p,_,q,rfl,rfl,rfl,(L.edge _ _).mpr l,t⟩

def At (M : ZFCModel.{0}) (H i p : M.obj) := ∃ z, M.atPair H i z ∧ z = M.ordered i p

theorem dAt (M : ZFCModel.{0}) (H i p : ℕ) :
    M.D (fun s => At M (s H) (s i) (s p)) := by unfold At; int16410

theorem advance (m : M.Map H M.omega S)
    (n : ∀ j, M.mem j M.omega → Next M L.edges D (M.app H j) (M.app H (M.succ j)))
    (a : At M H i p) : ∃ q, At M H (M.succ i) q ∧ Refines P q p ∧ M.atPair D i q := by
  obtain ⟨_,h,rfl⟩ := a
  have hi := (pair_domain m h).1
  obtain ⟨j,x,k,y,s,t,u,r,d⟩ := n _ hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((map_at m h).symm.trans s)
  subst k
  exact ⟨_,⟨_,(m.2 _ (M.laws.infinity.1.2 _ hi)).2,t⟩,(L.edge _ _).mp r,d⟩

theorem chain (d : DenseRows L D) (hp : P.valid p) :
    ∃ F, M.Map F M.omega L.carrier ∧ M.app F M.empty = p ∧
      ∀ i, M.mem i M.omega → Refines P (M.app F (M.succ i)) (M.app F i) ∧
        M.atPair D i (M.app F (M.succ i)) := by
  obtain ⟨S,s⟩ := M.cartesian M.omega L.carrier
  obtain ⟨f,m,t⟩ := step_map L s d
  have z := M.laws.infinity.1.1
  obtain ⟨H,w,v⟩ := M.iterate m ((s _).mpr ⟨_,p,z,(L.valid _).mpr hp,rfl⟩)
  have n (j) (hj : M.mem j M.omega) : Next M L.edges D (M.app H j) (M.app H (M.succ j)) := by
    rw [M.run_eval m w v j hj]
    exact t _ (w.2 _ hj).1
  have a : At M H M.empty p := ⟨_,v.1,rfl⟩
  have total : ∀ j, M.mem j M.omega → ∃ q, At M H j q := by
    refine M.induct (M.env H) (fun s => ∃ q, At M (s 1) (s 0) q)
      (by apply ZFCModel.D.some; apply dAt) ⟨_,a⟩ ?_
    rintro j _ ⟨q,g⟩
    obtain ⟨u,b,_⟩ := advance L w n (show At M H j q from g)
    exact ⟨u,b⟩
  have unique {i q r} (l : At M H i q) (h : At M H i r) : q = r := by
    obtain ⟨_,t,rfl⟩ := l
    obtain ⟨_,u,rfl⟩ := h
    exact (ordered_inj (M := M) ((map_at w t).symm.trans (map_at w u))).2
  obtain ⟨R,r⟩ := M.relate M.omega L.carrier (M.env H)
    (fun s => At M (s 2) (s 0) (s 1)) (by apply dAt)
  change M.Rel M.omega L.carrier R (At M H) at r
  obtain ⟨F,b,k⟩ := select r (fun i hi => by
    obtain ⟨q,a⟩ := total _ hi
    obtain ⟨_,_,l,_⟩ := advance L w n a
    exact ⟨q,(L.valid _).mpr l.2.1,a⟩)
  refine ⟨F,b,unique (k _ z) a,fun i hi => ?_⟩
  obtain ⟨q,u,e,l⟩ := advance L w n (k i hi)
  rw [unique (k _ (M.laws.infinity.1.2 _ hi)) u]
  exact ⟨e,l⟩

end IU13B1.Prepare
