import OrdinaryGround1634
import CohenGroundCCC16410

/-! The actual finite partial functions on both restricted grids satisfy
the internal countable chain condition. Compatibility is reflected by
taking the union on the original smaller grid. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj two_lt_K)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V}
  {d e X Y p q r i j : V.obj}

def Anti (P : Poset V) (A : V.obj) :=
  (∀ p, V.mem p A → P.valid p) ∧
  ∀ p q, V.mem p A → V.mem q A →
    (∃ s, Refines P s p ∧ Refines P s q) → p = q

def Chain (P : Poset V) (k : V.obj) :=
  ∀ A, Anti P A → V.AtMost A k

theorem graph_size (m : V.Map p d Y) : V.AtMost p d := by
  obtain ⟨f,s⟩ := V.defineRel p d (fun t x => ∃ y, t = V.ordered x y) (by slots1634)
  have tot (t) (ht : V.mem t p) : ∃ x, V.mem x d ∧ (∃ y, t = V.ordered x y) ∧
      ∀ u, V.mem u d → (∃ y, t = V.ordered u y) → u = x := by
    obtain ⟨x,hx,rfl⟩ := m.1 _ ht
    exact ⟨x,hx,⟨_,rfl⟩,fun _ _ ⟨_,a⟩ => (ordered_inj (M:=V) a).1.symm⟩
  obtain ⟨fm,k⟩ := s.map tot
  refine ⟨f,fm,?_⟩
  intro a b ha hb eq
  obtain ⟨_,_,rfl⟩ := m.1 _ ha
  obtain ⟨_,_,rfl⟩ := m.1 _ hb
  obtain ⟨_,t⟩ := k _ ha
  obtain ⟨_,u⟩ := k _ hb
  have h := (ordered_inj (M:=V) t).1.trans (eq.trans (ordered_inj (M:=V) u).1.symm)
  rw [h]

theorem to_add (grid : V.Product Y V.omega X) (sub : V.sub Y V.K)
    (m : Partial V X V.omega p) : V.AddCondition p := by
  obtain ⟨d,s,⟨n,hn,u⟩,k⟩ := m
  refine ⟨finite_of_le (trans (graph_size k) u) hn,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := k.1 _ ht
    obtain ⟨i,j,hi,hj,rfl⟩ := (grid x).mp (s _ hx)
    exact ⟨i,j,_,sub _ hi,hj,(k.2 _ hx).1,rfl⟩
  · exact fun _ _ _ _ a b => (map_at k a).symm.trans (map_at k b)

theorem union_read (V : ZFCModel.{0}) (x y z : V.obj) :
    V.mem z (V.sUnion (V.pair x y)) ↔ V.mem z x ∨ V.mem z y := by
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨a,ha,t⟩
    rcases (V.laws.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl t
    · exact .inr t
  · rintro (k|k)
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),k⟩
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),k⟩

theorem common (grid : V.Product Y V.omega X)
    (m : Partial V X V.omega p) (n : Partial V X V.omega q)
    (u : V.AddCondition r) (a : V.sub p r) (b : V.sub q r) :
    ∃ t, Refines (add V X V.omega) t p ∧ Refines (add V X V.omega) t q := by
  let t := V.sUnion (V.pair p q)
  have l : V.sub p t := fun _ h => (union_read _ _ _ _).mpr (.inl h)
  have k : V.sub q t := fun _ h => (union_read _ _ _ _).mpr (.inr h)
  have w : V.sub t r := fun _ h => ((union_read _ _ _ _).mp h).elim (a _) (b _)
  suffices vt : Partial V X V.omega t from ⟨t,⟨vt,m,l⟩,vt,n,k⟩
  obtain ⟨d,dx,⟨i,hi,hdi⟩,dm⟩ := m
  obtain ⟨e,ex,⟨j,hj,hej⟩,em⟩ := n
  let c := V.sUnion (V.pair d e)
  obtain ⟨s,hs,eq⟩ := finite_union (finite_of_le hdi hi) (finite_of_le hej hj)
  have sub : V.sub c X := fun _ h => ((union_read _ _ _ _).mp h).elim (dx _) (ex _)
  have val {x y} (hx : V.mem x c) (h : V.atPair t x y) : V.app t x = y := by
    obtain ⟨a,b,_,_,rfl⟩ := (grid x).mp (sub _ hx)
    exact V.laws.application t _ y h fun _ e => u.2.2 a b _ _ (w _ e) (w _ h)
  refine ⟨c,sub,⟨s,hs,IU16410.small_of_equinum eq⟩,?_,?_⟩
  · intro z hz
    rcases (union_read _ _ _ _).mp hz with m|m
    · obtain ⟨x,hx,rfl⟩ := dm.1 _ m
      have xc : V.mem x c := (union_read _ _ _ _).mpr (.inl hx)
      exact ⟨x,xc,congrArg (V.ordered x) (val xc hz).symm⟩
    · obtain ⟨x,hx,rfl⟩ := em.1 _ m
      have xc : V.mem x c := (union_read _ _ _ _).mpr (.inr hx)
      exact ⟨x,xc,congrArg (V.ordered x) (val xc hz).symm⟩
  · intro x hx
    rcases (union_read _ _ _ _).mp hx with m|m
    · have z := l _ (dm.2 _ m).2
      rw [val hx z]
      exact ⟨(dm.2 _ m).1,z⟩
    · have z := k _ (em.2 _ m).2
      rw [val hx z]
      exact ⟨(em.2 _ m).1,z⟩

theorem grid_ccc (grid : V.Product Y V.omega X) (sub : V.sub Y V.K) :
    Chain (add V X V.omega) V.omega := by
  intro A h
  apply ground_build_ccc V A
  refine ⟨fun _ m => to_add grid sub (h.1 _ m),?_⟩
  rintro p q hp hq ⟨r,u,l,k⟩
  exact h.2 _ _ hp hq (common grid (h.1 _ hp) (h.1 _ hq) u l k)

theorem real_ccc {v : Scale V} (D : Orders v) :
    Chain D.many V.omega ∧ Chain D.few V.omega := by
  have card := V.laws.K_spec.1.1
  have l := two_lt_K V
  have i : V.sub v.c V.K := by
    rcases v.third.1.2.2 _ card l with e|e
    · rw [e]; exact fun _ h => h
    · exact card.1.1 _ e
  exact ⟨grid_ccc D.large i,grid_ccc D.small (card.1.1 _ l)⟩

end IU1634.Native
