import IU13BGmPayoff

/-! Continuity between Cantor space and its square is literal pullback of
open sets. The finite-history estimates supply the required neighborhoods. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {P t f : M.obj}

def outOfSquare (M : ZFCModel.{u}) (P t f : M.obj) :=
  M.Map f P (M.power M.omega) ∧
  ∀ W, M.mem W t → ∃ T, OpenSquare M P t T ∧ Pre M P f W T

def intoSquare (M : ZFCModel.{u}) (P t f : M.obj) :=
  M.Map f (M.power M.omega) P ∧
  ∀ W, OpenSquare M P t W → ∃ T, M.mem T t ∧ Pre M (M.power M.omega) f W T

theorem cylinder (p : ∀ W, M.mem W t ↔ CantorOpen M W) (hn : M.mem n M.omega) (x : M.obj) :
    ∃ D, M.mem D t ∧ ∀ y, M.mem y D ↔ real M y ∧ same M n x y := by
  obtain ⟨D,d⟩ := M.cut (M.power M.omega) (push n (M.env x))
    (fun s => same M (s 1) (s 2) (s 0)) (by unfold same; int16410)
  change ∀ y, M.mem y D ↔ real M y ∧ same M n x y at d
  refine ⟨D,(p _).mpr ⟨fun _ h => ((d _).mp h).1,?_⟩,d⟩
  intro y hy
  refine ⟨n,hn,?_⟩
  intro z hz l
  exact (d _).mpr ⟨hz,fun j hj => (((d _).mp hy).2 j hj).trans (l j hj)⟩

theorem pre_set {X Y : M.obj} (m : M.Map f X Y) (W : M.obj) : ∃ T, Pre M X f W T := by
  obtain ⟨T,g⟩ := M.cut X (push f (M.env W))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.mem y (s 2)) (by int16410)
  refine ⟨T,fun x => (g x).trans (and_congr_right fun hx => ?_)⟩
  constructor
  · rintro ⟨y,t,l⟩
    change M.atPair f x y at t
    rw [map_at m t]
    exact l
  · exact fun h => ⟨_,(m.2 x hx).2,h⟩

theorem square_source (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (m : M.Map f P (M.power M.omega))
    (bound : ∀ x y x' y' n, real M x → real M y → real M x' → real M y' → M.mem n M.omega →
      same M n x x' → same M n y y' →
        same M n (M.app f (M.ordered x y)) (M.app f (M.ordered x' y'))) :
    outOfSquare M P t f := by
  refine ⟨m,?_⟩
  intro W w
  obtain ⟨T,h⟩ := pre_set m W
  refine ⟨T,⟨fun _ q => ((h _).mp q).1,?_⟩,h⟩
  intro x y hy
  obtain ⟨v,g⟩ := (h _).mp hy
  obtain ⟨a,b,hx,hy,r⟩ := (z _).mp v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) r
  obtain ⟨n,hn,l⟩ := ((p _).mp w).2 _ g
  obtain ⟨D,d,q⟩ := cylinder p hn x
  obtain ⟨E,e,j⟩ := cylinder p hn y
  refine ⟨D,E,d,e,(q _).mpr ⟨hx,.self _ _ _⟩,(j _).mpr ⟨hy,.self _ _ _⟩,?_⟩
  intro a b ha hb
  obtain ⟨s,u⟩ := (q _).mp ha
  obtain ⟨r,t⟩ := (j _).mp hb
  have m' := (z _).mpr ⟨a,b,s,r,rfl⟩
  exact (h _).mpr ⟨m',l _ (m.2 _ m').1 (bound _ _ _ _ _ hx hy s r hn u t)⟩

theorem two_lengths (r : M.mem i M.omega) (s : M.mem n M.omega) :
    ∃ m, M.mem m M.omega ∧ M.sub i m ∧ M.sub n m := by
  have o := M.omega_ord
  rcases o.2.2 _ _ r s with h|h|h
  · subst i
    exact ⟨n,s,fun _ e => e,fun _ e => e⟩
  · exact ⟨n,s,o.2.1 _ s _ h,fun _ e => e⟩
  · exact ⟨i,r,fun _ e => e,o.2.1 _ r _ h⟩

theorem square_target (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (m : M.Map f (M.power M.omega) P)
    (bound : ∀ x a b n, real M x → M.app f x = M.ordered a b → M.mem n M.omega →
      ∃ i, M.mem i M.omega ∧ ∀ x' a' b', real M x' → M.app f x' = M.ordered a' b' →
        same M i x x' → same M n a a' ∧ same M n b b') :
    intoSquare M P t f := by
  refine ⟨m,?_⟩
  intro W w
  obtain ⟨T,h⟩ := pre_set m W
  refine ⟨T,(p _).mpr ⟨fun _ q => ((h _).mp q).1,?_⟩,h⟩
  intro x hx
  obtain ⟨l,y⟩ := (h _).mp hx
  obtain ⟨a,b,_,_,v⟩ := (z _).mp (m.2 _ l).1
  rw [v] at y
  obtain ⟨D,E,d,e,r,s,g⟩ := w.2 _ _ y
  obtain ⟨i,hi,fst⟩ := ((p _).mp d).2 _ r
  obtain ⟨j,hj,snd⟩ := ((p _).mp e).2 _ s
  obtain ⟨n,hn,u,k⟩ := two_lengths hi hj
  obtain ⟨c,hc,q⟩ := bound x a b n l v hn
  refine ⟨c,hc,?_⟩
  intro x' t' f'
  obtain ⟨a',b',ha,hb,v'⟩ := (z _).mp (m.2 _ t').1
  obtain ⟨w₁,w₂⟩ := q _ _ _ t' v' f'
  refine (h _).mpr ⟨t',?_⟩
  rw [v']
  exact g _ _ (fst _ ha (w₁.restrict u)) (snd _ hb (w₂.restrict k))

end IU13B.ModelBT.Wadge
