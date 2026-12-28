import IU13BSparseRules

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

def Task (M : ZFCModel.{0}) (E w z v : M.obj) :=
  ∃ n p d m q, z = M.ordered n p ∧ M.atPair w n d ∧ m = M.succ n ∧
    v = M.ordered m q ∧ M.atPair E q p ∧
    (M.mem q d ∨ ∀ r, M.atPair E r p → ¬M.mem r d)

theorem machine (o : Ordered M C E) (h : M.Map w M.omega T) (k : M.Product M.omega C K) :
    ∃ u, M.Map u K K ∧ ∀ z, M.mem z K → Task M E w z (M.app u z) := by
  obtain ⟨R,d⟩ := M.relate K K (push E (M.env w))
    (fun s => Task M (s 2) (s 3) (s 0) (s 1)) (by unfold Task; sets16410)
  change M.Rel K K R (Task M E w) at d
  apply select d
  intro z hz
  obtain ⟨n,p,i,a,rfl⟩ := (k z).mp hz
  have ex : ∃ q, M.atPair E q p ∧ (M.mem q (M.app w n) ∨
      ∀ r, M.atPair E r p → ¬M.mem r (M.app w n)) := by
    by_cases b : ∃ q, M.atPair E q p ∧ M.mem q (M.app w n)
    · obtain ⟨q,v,r⟩ := b
      exact ⟨q,v,.inl r⟩
    exact ⟨p,o.1 _ a,.inr (fun q v r => b ⟨q,v,r⟩)⟩
  obtain ⟨q,b,v⟩ := ex
  exact ⟨_,(k _).mpr ⟨_,_,M.laws.infinity.1.2 _ i,(o.2.1 _ _ b).1,rfl⟩,
    n,p,_,_,q,rfl,(h.2 _ i).2,rfl,rfl,b,v⟩

theorem sequence (o : Ordered M C E) (h : M.Map w M.omega T) (hp : M.mem t C) :
    ∃ f, M.Map f M.omega C ∧ M.app f M.empty = t ∧
      ∀ n, M.mem n M.omega → M.atPair E (M.app f (M.succ n)) (M.app f n) ∧
        (M.mem (M.app f (M.succ n)) (M.app w n) ∨
          ∀ r, M.atPair E r (M.app f n) → ¬M.mem r (M.app w n)) := by
  obtain ⟨K,k⟩ := M.cartesian M.omega C
  obtain ⟨u,m,s⟩ := machine o h k
  have zero := M.laws.infinity.1.1
  obtain ⟨v,l,g⟩ := M.iterate m ((product_entry k _ _).mpr ⟨zero,hp⟩)
  have step (n a) (i : M.mem n M.omega) (e : M.app v n = M.ordered n a) :
      ∃ b, M.app v (M.succ n) = M.ordered (M.succ n) b ∧ M.atPair E b a ∧
        (M.mem b (M.app w n) ∨ ∀ r, M.atPair E r a → ¬M.mem r (M.app w n)) := by
    obtain ⟨n',p,_,_,q,x,y,rfl,z,b,v⟩ := s _ (l.2 _ i).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (e.symm.trans x)
    rw [map_at h y]
    exact ⟨q,(M.run_eval m l g _ i).trans z,b,v⟩
  have rows : ∀ n, M.mem n M.omega → ∃ a b, M.atPair v n b ∧ b = M.ordered n a := by
    refine M.induct (M.env v)
      (fun s => ∃ a b, M.atPair (s 1) (s 0) b ∧ b = M.ordered (s 0) a) (by int16410)
      ⟨t,_,g.1,rfl⟩ ?_
    rintro n i ⟨a,b,y,e⟩
    obtain ⟨q,z,_⟩ := step n a i ((map_at l y).trans e)
    exact ⟨q,_,(l.2 _ (M.laws.infinity.1.2 _ i)).2,z⟩
  obtain ⟨Y,j⟩ := M.relate M.omega C (M.env v)
    (fun s => M.atPair (s 2) (s 0) (M.ordered (s 0) (s 1))) (by
      exact BinaryNames.dRow M 5 0 0 1)
  change M.Rel M.omega C Y (fun n a => M.atPair v n (M.ordered n a)) at j
  obtain ⟨f,mf,q⟩ := select j (fun n i => by
    obtain ⟨a,_,u,rfl⟩ := rows n i
    have mv := (l.2 _ i).1
    rw [map_at l u] at mv
    exact ⟨a,((product_entry k _ _).mp mv).2,u⟩)
  have line (n) (i : M.mem n M.omega) : M.app v n = M.ordered n (M.app f n) := map_at l (q n i)
  refine ⟨f,mf,(ordered_inj (M := M) ((line _ zero).symm.trans (map_at l g.1))).2,?_⟩
  intro n i
  obtain ⟨b,z,a,c⟩ := step n _ i (line _ i)
  rw [(ordered_inj (M := M) ((line _ (M.laws.infinity.1.2 _ i)).symm.trans z)).2]
  exact ⟨a,c⟩

end IU13B1.Sparse
