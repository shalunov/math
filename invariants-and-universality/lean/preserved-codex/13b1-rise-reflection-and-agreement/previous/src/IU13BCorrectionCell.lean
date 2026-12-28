import IU13BCorrectionBook

namespace IU13B.ModelBT.Wadge.Projective.Columns
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
variable {M : ZFCModel.{0}}
  {A D H K T B P R S W U V X Y F t c f e a b x y i j k m n p q u v z : M.obj}
set_option maxHeartbeats 900000

def Cell (M : ZFCModel.{0}) (c f a i U : M.obj) :=
  ∃ k C, M.atPair a i k ∧ M.atPair f k U ∧ M.atPair c i C ∧ M.mem U C

def Test (M : ZFCModel.{0}) (A c f x y a n : M.obj) :=
  ∀ i j, M.mem i n → M.mem j n → ∃ U V z, Cell M c f a i U ∧ Cell M c f a j V ∧
    M.mem z U ∧ M.mem z V ∧ M.atPair A x z ∧ same M n y z

theorem dTest (M : ZFCModel.{0}) (A c f x y a n : ℕ) :
    M.D (fun s => Test M (s A) (s c) (s f) (s x) (s y) (s a) (s n)) := by
  unfold Test Cell same
  int16410

theorem tested (r : Index M A D T K e c f) (hy : real M y) (v : M.atPair A x y) :
    ∃ a, M.Map a M.omega M.omega ∧ ∀ n, M.mem n M.omega → Test M A c f x y a n := by
  obtain ⟨R,t⟩ := M.relate M.omega M.omega (push f (push c (M.env y)))
    (fun s => ∃ U C, M.atPair (s 2) (s 1) U ∧ M.atPair (s 3) (s 0) C ∧
      M.mem U C ∧ M.mem (s 4) U) (by int16410)
  change M.Rel M.omega M.omega R (fun i k => ∃ U C, M.atPair f k U ∧
    M.atPair c i C ∧ M.mem U C ∧ M.mem y U) at t
  obtain ⟨a,m,q⟩ := select t (fun i hi => by
    obtain ⟨h,p⟩ := r.list.2 _ hi
    obtain ⟨U,u,w⟩ := (r.covers.2 _ h).2.2 _ hy
    obtain ⟨k,hk,s⟩ := r.allCells U ((M.laws.union_spec _ _).mpr ⟨_,h,u⟩)
    exact ⟨k,hk,U,_,s ▸ (r.cells.2 _ hk).2,p,u,w⟩)
  have pick (i) (hi : M.mem i M.omega) : ∃ U, Cell M c f a i U ∧ M.mem y U := by
    obtain ⟨U,C,b,d,g,t⟩ := q i hi
    exact ⟨U,⟨_,_,(m.2 _ hi).2,b,d,g⟩,t⟩
  refine ⟨a,m,fun n hn i j hi hj => ?_⟩
  obtain ⟨U,u,m⟩ := pick i (M.omega_ord.1 _ hn _ hi)
  obtain ⟨V,w,k⟩ := pick j (M.omega_ord.1 _ hn _ hj)
  exact ⟨_,_,y,u,w,m,k,v,.self _ _ _⟩

theorem cell_unique (r : Index M A D T K e c f) (ma : M.Map a M.omega M.omega)
    (u : Cell M c f a i U) (v : Cell M c f a i V) : U = V := by
  obtain ⟨k,_,p,b,_⟩ := u
  obtain ⟨l,_,q,d,_⟩ := v
  have eq := (map_at ma p).symm.trans (map_at ma q)
  subst l
  exact (map_at r.cells b).symm.trans (map_at r.cells d)

theorem finite_test (u : Test M A c f x y a n) {y' a' : M.obj}
    (ma : M.Map a M.omega M.omega) (ma' : M.Map a' M.omega M.omega)
    (s : same M n y y') (h : extendsAt M n a a') : Test M A c f x y' a' n := by
  have cell (i U) (hi : M.mem i n) (v : Cell M c f a i U) : Cell M c f a' i U := by
    obtain ⟨k,C,p,t⟩ := v
    exact ⟨_,C,(ma'.2 _ (pair_domain ma p).1).2,by rw [←h _ hi,map_at ma p]; exact t⟩
  intro i j hi hj
  obtain ⟨U,V,z,b,d,l,k,m,w⟩ := u i j hi hj
  exact ⟨U,V,z,cell i U hi b,cell j V hj d,l,k,m,fun _ e => (s _ e).symm.trans (w _ e)⟩

def Part (M : ZFCModel.{0}) (A x U V : M.obj) :=
  ∀ z, M.mem z V ↔ M.mem z U ∧ M.atPair A x z

theorem family (r : Index M A D T K e c f) (a x : M.obj) :
    ∃ F, (∀ V, M.mem V F → M.sub V (M.power M.omega) ∧
      ∃ i U, M.mem i M.omega ∧ Cell M c f a i U ∧ Part M A x U V) ∧
      ∀ i U, M.mem i M.omega → Cell M c f a i U → ∃ V, M.mem V F ∧ Part M A x U V := by
  obtain ⟨F,h⟩ := M.cut (M.power (M.power M.omega))
    (push M.omega (push c (push f (push a (push A (M.env x))))))
    (fun s => ∃ i U, M.mem i (s 1) ∧ Cell M (s 2) (s 3) (s 4) i U ∧ Part M (s 5) (s 6) U (s 0))
    (by unfold Cell Part; int16410)
  change ∀ V, M.mem V F ↔ M.mem V (M.power (M.power M.omega)) ∧
    ∃ i U, M.mem i M.omega ∧ Cell M c f a i U ∧ Part M A x U V at h
  refine ⟨F,fun _ t => ⟨(M.laws.power_spec _ _).mp ((h _).mp t).1,((h _).mp t).2⟩,?_⟩
  intro i U hi p
  obtain ⟨V,g⟩ := M.cut U (push A (M.env x))
    (fun s => M.atPair (s 1) (s 2) (s 0)) (by int16410)
  change Part M A x U V at g
  refine ⟨V,(h _).mpr ⟨(M.laws.power_spec _ _).mpr ?_,i,U,hi,p,g⟩,g⟩
  obtain ⟨_,C,_,_,q,w⟩ := p
  exact fun _ t => (r.covers.2 _ (pair_domain r.list q).2).2.1 _ w _ ((g _).mp t).1

end IU13B.ModelBT.Wadge.Projective.Columns
