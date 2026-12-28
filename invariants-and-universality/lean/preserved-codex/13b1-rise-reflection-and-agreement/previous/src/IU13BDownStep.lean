import IU13BDownSkolem

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

def Expand (M : ZFCModel.{0}) (F A B : M.obj) :=
  M.sub A B ∧ (∀ x y, M.mem x A → M.mem y A → ∃ z, z = M.ordered x y ∧ M.mem z B) ∧
    (∀ f x y, M.mem f F → M.mem x A → M.atPair f x y → M.mem y B)

theorem step (p : Paired M T) (q : Requests M T F) (s : M.sub A T) (a : M.AtMost A M.omega) :
    ∃ B, M.sub B T ∧ M.AtMost B M.omega ∧ Expand M F A B := by
  obtain ⟨J,j⟩ := M.cartesian A A
  obtain ⟨I,i⟩ := M.cartesian F A
  obtain ⟨R,r⟩ := M.relate I T (M.env T)
    (fun v => ∃ f x, v 0 = M.ordered f x ∧ M.atPair f x (v 1)) (by int16410)
  change M.Rel I T R (fun t y => ∃ f x, t = M.ordered f x ∧ M.atPair f x y) at r
  obtain ⟨Y,sm,e⟩ := small_image r (count_product i q.1 a) (by
    intro t ht u v _ _
    obtain ⟨f,x,hf,hx,rfl⟩ := (i _).mp ht
    rintro ⟨_,_,b,l⟩ ⟨_,_,c,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) c
    exact (map_at (q.2 _ hf) l).symm.trans (map_at (q.2 _ hf) k))
  obtain ⟨K,k,d⟩ := join_small a (count_product j a a)
  obtain ⟨B,b,u⟩ := join_small k sm
  refine ⟨B,?_,b,fun _ v => (u _).mpr (.inl ((d _).mpr (.inl v))),?_,?_⟩
  · intro z hz
    rcases (u _).mp hz with l|l
    · rcases (d _).mp l with m|m
      · exact s _ m
      obtain ⟨x,y,hx,hy,rfl⟩ := (j _).mp m
      exact p x y (s _ hx) (s _ hy)
    exact ((e _).mp l).1
  · intro x y hx hy
    exact ⟨_,rfl,(u _).mpr (.inl ((d _).mpr (.inr ((j _).mpr ⟨x,y,hx,hy,rfl⟩))))⟩
  intro f x y hf hx w
  exact (u _).mpr (.inr ((e _).mpr ⟨(pair_domain (q.2 _ hf) w).2,_,
    (i _).mpr ⟨_,_,hf,hx,rfl⟩,_,_,rfl,w⟩))

theorem stages (p : Paired M T) (q : Requests M T F) (s : M.sub A T)
    (a : M.AtMost A M.omega) :
    ∃ H B, M.Map H M.omega B ∧ M.atPair H M.empty A ∧
      ∀ i, M.mem i M.omega → M.sub (M.app H i) T ∧ M.AtMost (M.app H i) M.omega ∧
        Expand M F (M.app H i) (M.app H (M.succ i)) := by
  obtain ⟨B,b⟩ := M.cut (M.power T) (M.env M.omega)
    (fun r => M.AtMost (r 0) (r 1)) (by sets16410)
  have spec (D) : M.mem D B ↔ M.sub D T ∧ M.AtMost D M.omega :=
    (b D).trans (and_congr (M.laws.power_spec _ _) Iff.rfl)
  obtain ⟨R,r⟩ := M.relate B B (M.env F) (fun u => Expand M (u 2) (u 0) (u 1))
    (by unfold Expand; int16410)
  change M.Rel B B R (Expand M F) at r
  obtain ⟨f,m,t⟩ := select r (fun D h => by
    obtain ⟨g,z⟩ := (spec D).mp h
    obtain ⟨E,k,l,w⟩ := step p q g z
    exact ⟨E,(spec E).mpr ⟨k,l⟩,w⟩)
  obtain ⟨H,u,v⟩ := M.iterate m ((spec A).mpr ⟨s,a⟩)
  refine ⟨H,B,u,v.1,?_⟩
  intro i hi
  obtain ⟨e,g⟩ := (spec _).mp (u.2 _ hi).1
  rw [M.run_eval m u v _ hi]
  exact ⟨e,g,t _ (u.2 _ hi).1⟩

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
