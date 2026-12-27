import IU13BLElementary

/-! Relativization to a set in a larger structure. The last coordinate
stores the set parameter. Only the first n coordinates are quantified. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

def Extends (M : ZFCModel.{0}) (n A s t : M.obj) :=
  M.atPair t n A ∧ ∀ k, M.mem k n → ∃ y, M.atPair s k y ∧ M.atPair t k y

theorem extends_iff (m : M.Map s n A) (p : M.Map t (M.succ n) X) :
    Extends M n A s t ↔ M.app t n = A ∧ ∀ k, M.mem k n → M.app s k = M.app t k := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨map_at p h,fun k hk => ?_⟩
    obtain ⟨_,x,y⟩ := g _ hk
    exact (map_at m x).trans (map_at p y).symm
  · rintro ⟨h,g⟩
    refine ⟨?_,fun k hk => ⟨_,(m.2 _ hk).2,?_⟩⟩
    · rw [← h]
      exact (p.2 _ (at_top _ _)).2
    rw [g _ hk]
    exact (p.2 _ (below_top hk)).2

theorem extend_tuple (mx : M.isTrans X) (ma : M.mem A X) (m : M.Map s n A) :
    ∃ t, M.Map t (M.succ n) X ∧ Extends M n A s t := by
  obtain ⟨r,u⟩ := M.relate (M.succ n) X (push n (push A (M.env s)))
    (fun v => (v 0 = v 2 ∧ v 1 = v 3) ∨ M.atPair (v 4) (v 0) (v 1)) (by int16410)
  change M.Rel (M.succ n) X r (fun i x => (i = n ∧ x = A) ∨ M.atPair s i x) at u
  have good (i) (hi : M.mem i (M.succ n)) : ∃ x, M.mem x X ∧
      ((i = n ∧ x = A) ∨ M.atPair s i x) := by
    rcases (M.mem_succ _ _).mp hi with g|rfl
    · exact ⟨_,mx _ ma _ (m.2 _ g).1,.inr (m.2 _ g).2⟩
    · exact ⟨_,ma,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨t,p,h⟩ := select u good
  refine ⟨_,p,(extends_iff m p).mpr ⟨?_,?_⟩⟩
  · exact ((h _ (at_top _ _)).resolve_right fun d =>
      not_self M n (pair_domain m d).1).2
  · intro i hi
    exact map_at m ((h _ (below_top hi)).resolve_left fun d => not_self M n (d.1 ▸ hi))

def Region (M : ZFCModel.{0}) (n A U F D B : M.obj) :=
  M.sub D U ∧ M.sub B F ∧ ∀ s t, M.mem s U → M.mem t F →
    Extends M n A s t → (M.mem s D ↔ M.mem t B)

theorem dRegion (M : ZFCModel.{0}) (n A U F D B : ℕ) :
    M.D (fun v => Region M (v n) (v A) (v U) (v F) (v D) (v B)) := by
  unfold Region Sets.sub Extends
  int16410

theorem region_atom (u : codes M n A U) (f : codes M (M.succ n) X F)
    (hi : M.mem i n) (hj : M.mem j n) {b : Prop}
    (r : atom M U D i j b) (q : atom M F B i j b) :
    Region M n A U F D B := by
  refine ⟨fun _ h => ((r _).mp h).1,fun _ h => ((q _).mp h).1,?_⟩
  intro s t hs ht k
  have z := ((extends_iff ((u _).mp hs) ((f _).mp ht)).mp k).2
  rw [r,q,and_iff_right hs,and_iff_right ht,z i hi,z j hj]

end IU13B1.Large.Lift
