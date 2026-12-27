import PermJoinFinite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {j i x' y' : M.obj}

/-- The two printed equivariance requirements are kept separate from the
parameter inequality and from the residual law. -/
structure Diagram (M : Sets.{u}) (I J G H U K L δ : M.obj) : Prop where
  sub : M.sub U I
  marked : M.sub K J
  rest : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K
  fn : M.Map δ U K
  onto : M.Onto δ U K
  inv : ∀ g, M.mem g G → ∀ i, M.mem i I → (M.mem i U ↔ M.mem (M.app g i) U)
  align : ∀ g, M.mem g G → ∃ h, M.mem h H ∧
    (∀ j, M.mem j L → M.app h j = j) ∧
    ∀ i, M.mem i U → M.app δ (M.app g i) = M.app h (M.app δ i)

theorem fiber_move (dg : Diagram M I J G H U K L δ)
    (ag : action M C I a G) (ah : action M C J b H)
    (hg : M.mem g G) (hh : M.mem h H) (e : ∀ i, M.mem i U →
      M.app δ (M.app g i) = M.app h (M.app δ i)) (m : M.mem j K) :
    M.mem (M.app h j) K ∧
    ∀ t, M.mem t U → M.app δ t = M.app h j →
      ∃ i, M.mem i U ∧ M.app δ i = j ∧ M.app g i = t := by
  obtain ⟨i,iu,ei⟩ := dg.onto j m
  have v := (dg.fn.2 _ ((dg.inv _ hg _ (dg.sub _ iu)).mp iu)).1
  rw [e _ iu,ei] at v
  refine ⟨v,?_⟩
  intro t n a'
  obtain ⟨u,mi,eq⟩ := (ag.2.2 _ hg).2.2.1 _ (dg.sub _ n)
  have mu := (dg.inv _ hg u mi).mpr (eq.symm ▸ n)
  refine ⟨u,mu,(ah.2.2 _ hh).2.1 _ _ (dg.marked _ (dg.fn.2 _ mu).1) (dg.marked _ m) ?_,eq⟩
  rw [← e u mu,eq,a']

theorem upper_move (ml : MachineLaws M C d) (dg : Diagram M I J G H U K L δ)
    (ag : action M C I a G) (ah : action M C J b H)
    (hg : M.mem g G) (hh : M.mem h H) (e : ∀ i, M.mem i U →
      M.app δ (M.app g i) = M.app h (M.app δ i))
    (readback : ∀ i, M.mem i I → M.app x' i = M.app x (M.app g i))
    (m : M.mem j K) (w : M.obj) :
    Upper M C b U δ x' j w ↔ Upper M C b U δ x (M.app h j) w := by
  have a₁ := (ah.1.2 _ (dg.marked _ m)).1
  have a₂ := (ah.1.2 _ ((ah.2.2 _ hh).1.2 _ (dg.marked _ m)).1).1
  have eq := (ah.2.2 _ hh).2.2.2.1 _ (dg.marked _ m)
  constructor
  · rintro ⟨wc,hw,q⟩
    refine ⟨wc,ml.trans a₂ a₁ wc eq.2 hw,?_⟩
    intro t n dt
    obtain ⟨i,iu,k,rfl⟩ := (fiber_move dg ag ah hg hh e m).2 t n dt
    rw [← readback _ (dg.sub _ iu)]
    exact q i iu k
  · rintro ⟨wc,hw,q⟩
    refine ⟨wc,ml.trans a₁ a₂ wc eq.1 hw,?_⟩
    intro i n di
    rw [readback _ (dg.sub _ n)]
    exact q _ ((dg.inv _ hg _ (dg.sub _ n)).mp n) (by rw [e _ n,di])

include z
theorem block_move (ml : MachineLaws M C d) (dg : Diagram M I J G H U K L δ)
    (ag : action M C I a G) (ah : action M C J b H)
    (hg : M.mem g G) (hh : M.mem h H) (e : ∀ i, M.mem i U →
      M.app δ (M.app g i) = M.app h (M.app δ i))
    (readback : ∀ i, M.mem i I → M.app x' i = M.app x (M.app g i))
    (m : M.mem j K) (v : Block M C b U δ x (M.app h j) y)
    (v' : Block M C b U δ x' j y') : y' = y := by
  apply z.ext
  intro w
  rw [v' w,v w]
  unfold Least
  simp only [upper_move ml dg ag ah hg hh e readback m]

/-- Existence of the ordered marked array, including empty K. -/
theorem marked_array (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C R)
    (hi : KF M I) (hb : M.Map b J C) (hu : M.sub U I) (hk : M.sub K J)
    (hd : M.Map δ U K) (hx : tuple M C I x) :
    ∃ y, tuple M C K y ∧ ∀ j, M.mem j K → Block M C b U δ x j (M.app y j) := by
  have e (j) (m : M.mem j K) := cell_iff z cr hb hu hd hx (hk _ m)
  obtain ⟨y,hy,v⟩ := unique_graph z (X:=K) (Y:=M.power C) (R:=Cell M C R b U δ x)
    (dCell C R b U δ (IU823FO.V.const x) (IU823FO.V.root (Link.carrier z)).up
      (IU823FO.V.last _))
    (by
      intro j m
      obtain ⟨t,p,q⟩ := block_set z cr hb hu hd hx (hk _ m)
      exact ⟨t,p,(e _ m t).mpr q⟩)
    (fun _ m _ _ p _ _ q => z.ext _ _ (fun w =>
      ((e _ m _).mp q w).trans ((e _ m _).mp p w).symm))
  have k (j) (m : M.mem j K) := (e j m _).mp (v j m)
  refine ⟨y,⟨hy,?_⟩,k⟩
  intro j m
  obtain ⟨w,h⟩ := finite_least z hc dd ml cr hi hb hu hd hx (hk _ m)
  exact block_degree ml hb hu hx (hk _ m) h (k j m)
end IU874.PermJoin
