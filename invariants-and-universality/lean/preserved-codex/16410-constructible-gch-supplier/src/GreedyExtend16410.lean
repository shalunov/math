import GreedyUnion16410

/-! Adding the prescribed next point by set operations on
the constructible subtype. Outside the new domain the order is empty. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s x : Obj M}

theorem adjoin_point (A x : Obj M) : ∃ B, ∀ y, mem M y B ↔ mem M y A ∨ y=x := by
  refine ⟨unionL M (pairL M A (pairL M x x)),fun y => ?_⟩
  rw [obj_union]
  constructor
  · rintro ⟨z,m,u⟩
    rcases (obj_pair _ _ _).mp m with rfl|rfl
    · exact .inl u
    exact .inr (((obj_pair _ _ _).mp u).elim id id)
  rintro (a|rfl)
  · exact ⟨A,(obj_pair _ _ _).mpr (.inl rfl),a⟩
  exact ⟨_,(obj_pair _ _ _).mpr (.inr rfl),(obj_pair _ _ _).mpr (.inl rfl)⟩

theorem adjoin_order (r : Obj M) (e : ∀ y, mem M y B ↔ mem M y A ∨ y=x) :
    ∃ s, ∀ p q, hit M s p q ↔ mem M p A ∧ ((mem M q A ∧ hit M r p q) ∨ q=x) := by
  have t : Test M (fun v => ∃ p q, v 0 = ordPair M p q ∧ mem M p (v 1) ∧
      ((mem M q (v 1) ∧ hit M (v 2) p q) ∨ q=v 3)) := by inner16410
  obtain ⟨g,u⟩ := t
  obtain ⟨s,a⟩ := obj_separation g (push A (push r (fun _ => x))) (powerL M (powerL M B))
  have spec (z) : mem M z s ↔ mem M z (powerL M (powerL M B)) ∧
      ∃ p q, z = ordPair M p q ∧ mem M p A ∧ ((mem M q A ∧ hit M r p q) ∨ q=x) :=
    (a _).trans (and_congr Iff.rfl (u _))
  refine ⟨s,fun p q => ?_⟩
  constructor
  · intro m
    obtain ⟨_,i,j,l,h⟩ := (spec _).mp m
    obtain ⟨rfl,rfl⟩ := hit_unique l
    exact h
  rintro ⟨b,d⟩
  have c := (e q).mpr (Or.imp_left And.left d)
  exact (spec _).mpr ⟨pair_bound ((e _).mpr (.inl b)) c,p,q,rfl,b,d⟩

theorem adjoin_iwo (iw : IWO M A r) (n : ¬mem M x A)
    (e : ∀ y, mem M y B ↔ mem M y A ∨ y=x)
    (u : ∀ p q, hit M s p q ↔ mem M p A ∧ ((mem M q A ∧ hit M r p q) ∨ q=x)) :
    IWO M B s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p _ t
    obtain ⟨a,⟨_,l⟩|rfl⟩ := (u _ _).mp t
    · exact iw.1 _ a l
    exact n a
  · intro p q y _ _ _ v w
    obtain ⟨b,d⟩ := (u _ _).mp w
    obtain ⟨a,⟨_,l⟩|rfl⟩ := (u _ _).mp v
    · apply (u _ _).mpr
      refine ⟨a,Or.imp_left ?_ d⟩
      exact fun ⟨c,k⟩ => ⟨c,iw.2.1 _ _ _ a b c l k⟩
    exact (n b).elim
  · intro p q a b
    rw [u,u]
    rcases (e _).mp a with m|rfl <;> rcases (e _).mp b with k|rfl
    · exact Or.imp id (Or.imp (fun d => ⟨m,.inl ⟨k,d⟩⟩)
        (fun d => ⟨k,.inl ⟨m,d⟩⟩)) (iw.2.2.1 p q m k)
    · exact .inr (.inl ⟨m,.inr rfl⟩)
    · exact .inr (.inr ⟨k,.inr rfl⟩)
    exact .inl rfl
  intro S sub ne
  by_cases h : ∃ y, mem M y S ∧ mem M y A
  · obtain ⟨D,d⟩ := obj_separation (.mem 0 1) (fun _ => A) S
    have spec (y) : mem M y D ↔ mem M y S ∧ mem M y A := d y
    obtain ⟨y,t⟩ := h
    obtain ⟨z,m,g⟩ := iw.2.2.2 D (fun i a => ((spec _).mp a).2) ⟨y,(spec _).mpr t⟩
    obtain ⟨a,b⟩ := (spec _).mp m
    refine ⟨z,a,fun i j k => ?_⟩
    obtain ⟨c,⟨_,l⟩|rfl⟩ := (u _ _).mp k
    · exact g _ ((spec _).mpr ⟨j,c⟩) l
    exact n b
  obtain ⟨z,m⟩ := ne
  have q := (e _).mp (sub z m)
  rcases q with b|rfl
  · exact (h ⟨_,m,b⟩).elim
  exact ⟨_,m,fun i j k => h ⟨i,j,((u _ _).mp k).1⟩⟩

theorem RunOK.extend (h : RunOK M U I T A r) (g : Greedy M U I T A r x) :
    ∃ B s, RunOK M U I T B s ∧ mem M x B := by
  obtain ⟨B,e⟩ := adjoin_point A x
  obtain ⟨s,u⟩ := adjoin_order r e
  have keep (p q) (a : mem M p A) (b : mem M q A) : hit M r p q ↔ hit M s p q := by
    rw [u]
    refine ⟨fun t => ⟨a,.inl ⟨b,t⟩⟩,?_⟩
    rintro ⟨_,⟨_,l⟩|rfl⟩
    · exact l
    exact (g.2.1 b).elim
  refine ⟨B,s,⟨adjoin_iwo h.1 g.2.1 e u,?_⟩,(e _).mpr (.inr rfl)⟩
  intro y m
  rcases (e _).mp m with a|rfl
  · obtain ⟨D,d,j⟩ := h.2 _ a
    refine ⟨D,fun z => ?_,greedy_congr j (fun p q b c =>
      keep _ _ ((d _).mp b).1 ((d _).mp c).1)⟩
    rw [d]
    constructor
    · rintro ⟨b,l⟩
      exact ⟨(e _).mpr (.inl b),(keep _ _ b a).mp l⟩
    rintro ⟨_,l⟩
    have b := ((u _ _).mp l).1
    exact ⟨b,(keep _ _ b a).mpr l⟩
  refine ⟨A,fun z => ?_,greedy_congr g keep⟩
  exact ⟨fun b => ⟨(e _).mpr (.inl b),(u _ _).mpr ⟨b,.inr rfl⟩⟩,
    fun t => ((u _ _).mp t.2).1⟩

end IU16410.Construct.GreedyOrder
