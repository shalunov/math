import IU13BDownStep

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

theorem closure (p : Paired M T) (q : Requests M T F) (s : M.sub A T) (a : M.AtMost A M.omega) :
    ∃ X, M.sub A X ∧ M.sub X T ∧ M.AtMost X M.omega ∧ Paired M X ∧ Stable M X F := by
  obtain ⟨H,B,m,r,h⟩ := stages p q s a
  obtain ⟨R,d⟩ := M.relate M.omega T (M.env H)
    (fun z => ∃ Y, M.atPair (z 2) (z 0) Y ∧ M.mem (z 1) Y) (by int16410)
  change M.Rel M.omega T R (fun i x => ∃ Y, M.atPair H i Y ∧ M.mem x Y) at d
  obtain ⟨X,c,l⟩ := small_union d (M.refl_bound _) (by
    intro i hi D k
    refine ZFCModel.trans (sub_bound (b := M.app H i) ?_) (h _ hi).2.1
    intro x hx
    obtain ⟨_,Y,u,v⟩ := (k _).mp hx
    rwa [map_at m u])
  have inside (i) (hi : M.mem i M.omega) : M.sub (M.app H i) X :=
    fun _ y => (l _).mpr ⟨(h _ hi).1 _ y,i,hi,_,(m.2 _ hi).2,y⟩
  have occurs (x) (hx : M.mem x X) : ∃ i, M.mem i M.omega ∧ M.mem x (M.app H i) := by
    obtain ⟨_,i,hi,Y,u,v⟩ := (l _).mp hx
    exact ⟨i,hi,by rwa [map_at m u]⟩
  refine ⟨X,map_at m r ▸ inside _ M.laws.infinity.1.1,fun _ u => ((l _).mp u).1,c,?_,?_⟩
  · intro x y hx hy
    obtain ⟨i,hi,a'⟩ := occurs _ hx
    obtain ⟨j,hj,b'⟩ := occurs _ hy
    have next (k) (hk : M.mem k M.omega) (u : M.mem x (M.app H k)) (v : M.mem y (M.app H k)) :
        M.mem (M.ordered x y) X := by
      obtain ⟨_,rfl,w⟩ := (h _ hk).2.2.2.1 x y u v
      exact inside _ (M.laws.infinity.1.2 _ hk) _ w
    have nest := IU13B1.Prepare.nested m (fun i hi => (h i hi).2.2.1)
    rcases M.omega_ord.2.2 _ _ hi hj with rfl|v|v
    · exact next i hi a' b'
    · exact next j hj (nest _ hj _ v _ a') b'
    exact next i hi a' (nest _ hi _ v _ b')
  intro f hf x hx
  obtain ⟨i,hi,w⟩ := occurs _ hx
  exact inside _ (M.laws.infinity.1.2 _ hi) _
    ((h _ hi).2.2.2.2 _ _ _ hf w ((q.2 _ hf).2 _ ((h _ hi).1 _ w)).2)

theorem start (s : M.sub M.omega T) (x' : M.mem x T) (y' : M.mem y T) (w' : M.mem w T) :
    ∃ A, M.sub A T ∧ M.AtMost A M.omega ∧ M.sub M.omega A ∧ M.mem x A ∧ M.mem y A ∧ M.mem w A := by
  obtain ⟨B,b,k⟩ := small_add (M.refl_bound M.omega) x
  obtain ⟨C,c,l⟩ := small_add b y
  obtain ⟨A,a,m⟩ := small_add c w
  refine ⟨A,?_,a,fun _ h => (m _).mpr (.inl ((l _).mpr (.inl ((k _).mpr (.inl h))))),
    (m _).mpr (.inl ((l _).mpr (.inl ((k _).mpr (.inr rfl))))),
    (m _).mpr (.inl ((l _).mpr (.inr rfl))),(m _).mpr (.inr rfl)⟩
  intro z u
  rw [m,l,k] at u
  rcases u with ((h|rfl)|rfl)|rfl
  · exact s _ h
  · exact x'
  · exact y'
  exact w'

theorem subset (p : Paired M T) (q : Requests M T F)
    (s : M.sub M.omega T) (x' : M.mem x T) (y' : M.mem y T) (w' : M.mem w T) :
    ∃ X, M.sub X T ∧ M.Equinum M.omega X ∧ Paired M X ∧ Stable M X F ∧
      M.sub M.omega X ∧ M.mem x X ∧ M.mem y X ∧ M.mem w X := by
  obtain ⟨A,a,c,m,v,l,d⟩ := start s x' y' w'
  obtain ⟨X,h,u,k,b,t⟩ := closure p q a c
  have r : M.sub M.omega X := fun _ f => h _ (m _ f)
  exact ⟨X,u,ZFCModel.antisymm (sub_bound r) k,b,t,r,h _ v,h _ l,h _ d⟩

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
