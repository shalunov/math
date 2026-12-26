import Product16411

/-! Descending invariant entourages. Induction and recursion use internal ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s u : M.obj}

def Pt (G : GroupCode M) := {x // M.mem x G.carrier}

instance points (G : GroupCode M) : Group (Pt G) where
  one := ⟨G.id,G.unit_mem⟩
  mul a b := ⟨G.prod a.val b.val,closed G a.property b.property⟩
  inv a := ⟨G.inverse a.val,(G.unary.2 _ a.property).1⟩
  mul_assoc a b c := Subtype.ext (G.assoc _ _ _ a.property b.property c.property)
  one_mul a := Subtype.ext (G.unit_law _ a.property).1
  mul_one a := Subtype.ext (G.unit_law _ a.property).2
  inv_mul_cancel a := Subtype.ext (G.inv_law _ a.property).1

structure Scale (G : GroupCode M) (s u : M.obj) : Prop where
  top : HausdorffSIN G s
  graph : M.Map u M.omega s
  unit : ∀ i, M.mem i M.omega → M.mem G.id (M.app u i)
  stable : ∀ i, M.mem i M.omega → Stable M G.carrier G.mul G.inv (M.app u i)
  step : ∀ i, M.mem i M.omega → ∀ x y, M.mem x (M.app u (M.succ i)) →
    M.mem y (M.app u (M.succ i)) → M.mem (G.prod x y) (M.app u i)

theorem zero (M : ZFCModel.{u}) : M.mem M.empty M.omega := M.laws.infinity.1.1
theorem nextN {i : M.obj} (hi : M.mem i M.omega) : M.mem (M.succ i) M.omega :=
  M.laws.infinity.1.2 _ hi

theorem Scale.opened (h : Scale G s u) {i} (hi : M.mem i M.omega) :
    M.mem (M.app u i) s := (h.graph.2 _ hi).1

theorem Scale.desc (h : Scale G s u) {i} (hi : M.mem i M.omega) :
    M.sub (M.app u (M.succ i)) (M.app u i) := by
  intro x hx
  have a := h.step i hi _ _ hx (h.unit _ (nextN hi))
  rw [GroupCode.prod,(G.unit_law x (h.top.subsets _ (h.opened (nextN hi)) _ hx)).2] at a
  exact a

theorem Scale.anti (h : Scale G s u) {i j} (hj : M.mem j M.omega) (ij : M.mem i j) :
    M.sub (M.app u j) (M.app u i) := by
  let L (m : M.obj) := ∀ n A B, M.mem n m → M.atPair u n A → M.atPair u m B → M.sub B A
  have all (m) (hm : M.mem m M.omega) : L m := by
    refine M.induct (M.env u) (fun a => ∀ n A B, M.mem n (a 0) →
      M.atPair (a 1) n A → M.atPair (a 1) (a 0) B → M.sub B A)
        (by sets16410) ?_ ?_ m hm
    · exact fun _ _ _ p => (M.laws.empty_spec _ p).elim
    · intro n hn ih
      change L n at ih
      change L (M.succ n)
      intro l A B e p q
      rw [← map_at h.graph q]
      rcases (M.mem_succ _ _).mp e with en|rfl
      · exact fun _ t => ih _ _ _ en p (h.graph.2 _ hn).2 _ (h.desc hn _ t)
      · rw [← map_at h.graph p]
        exact h.desc hn
  exact all j hj _ _ _ ij (h.graph.2 _ (M.omega_ord.1 j hj i ij)).2 (h.graph.2 _ hj).2

theorem Scale.common (h : Scale G s u) {i j} (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ l, M.mem l M.omega ∧ M.sub (M.app u l) (M.app u i) ∧ M.sub (M.app u l) (M.app u j) := by
  rcases M.omega_ord.2.2 _ _ hi hj with rfl|p|p
  · exact ⟨_,hi,fun _ v => v,fun _ v => v⟩
  · exact ⟨_,hj,h.anti hj p,fun _ v => v⟩
  · exact ⟨_,hi,fun _ v => v,h.anti hi p⟩

def Near (V : M.obj) (x y : Pt G) :=
  M.mem (x⁻¹ * y).val V ∧ M.mem (y⁻¹ * x).val V

theorem Near.mono {V W : M.obj} {x y : Pt G} (a : Near V x y) (sub : M.sub V W) : Near W x y :=
  ⟨sub _ a.1,sub _ a.2⟩

theorem Near.symm {V : M.obj} {x y : Pt G} (a : Near V x y) : Near V y x := ⟨a.2,a.1⟩

theorem Near.left {V : M.obj} {x y : Pt G} (a : Near V x y) (g : Pt G) :
    Near V (g*x) (g*y) := by
  unfold Near
  rw [mul_inv_rev,mul_inv_rev,mul_assoc,mul_assoc y⁻¹,inv_mul_cancel_left,inv_mul_cancel_left]
  exact a

variable {i : M.obj} {x y z : Pt G}
theorem Scale.refl (h : Scale G s u) (hi : M.mem i M.omega) (x : Pt G) :
    Near (M.app u i) x x := by
  unfold Near
  rw [inv_mul_cancel]
  exact ⟨h.unit i hi,h.unit i hi⟩

theorem Scale.tri (h : Scale G s u) (hi : M.mem i M.omega)
    (a : Near (M.app u (M.succ i)) x y) (b : Near (M.app u (M.succ i)) y z) :
    Near (M.app u i) x z := by
  have f : M.mem ((x⁻¹*y)*(y⁻¹*z)).val (M.app u i) := h.step _ hi _ _ a.1 b.1
  have r : M.mem ((z⁻¹*y)*(y⁻¹*x)).val (M.app u i) := h.step _ hi _ _ b.2 a.2
  rw [mul_assoc,mul_inv_cancel_left] at f r
  exact ⟨f,r⟩

theorem Scale.right (h : Scale G s u) (hi : M.mem i M.omega)
    (a : Near (M.app u i) x y) (g : Pt G) : Near (M.app u i) (x*g) (y*g) := by
  have st := (Top.stable (G := G) (h.top.subsets _ (h.opened hi))).mp (h.stable i hi)
  have aux (w : Pt G) (e : M.mem w.val (M.app u i)) :
      M.mem (g⁻¹ * w * g).val (M.app u i) := by
    have b : M.mem (g⁻¹ * w * (g⁻¹)⁻¹).val (M.app u i) := st _ _ (g⁻¹).property e
    rw [inv_inv] at b
    exact b
  unfold Near
  rw [mul_inv_rev,mul_inv_rev,← mul_assoc,← mul_assoc (g⁻¹ * y⁻¹),mul_assoc g⁻¹,mul_assoc g⁻¹ y⁻¹]
  exact ⟨aux _ a.1,aux _ a.2⟩

theorem Scale.flip (h : Scale G s u) (hi : M.mem i M.omega) (a : Near (M.app u i) x y) :
    Near (M.app u i) x⁻¹ y⁻¹ := by
  have b := h.right hi (a.symm.left x⁻¹) y⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel,one_mul] at b
  exact b

theorem Scale.neighborhood (h : Scale G s u) (hi : M.mem i M.omega) (x : Pt G) :
    ∃ V, M.mem V s ∧ M.mem x.val V ∧ ∀ y : Pt G, M.mem y.val V → Near (M.app u i) x y := by
  have e : M.mem (G.prod (G.inverse x.val) x.val) (M.app u i) := (h.refl hi x).1
  obtain ⟨A,B,a,b,p,q,k⟩ := h.top.mul _ _ (G.unary.2 _ x.property).1 x.property _
    (h.opened hi) e
  obtain ⟨D,d,m,j⟩ := h.top.inv _ x.property _ a p
  obtain ⟨F,f,l⟩ := meet_open h.top.toGroupTopology b d
  exact ⟨F,f,(l _).mpr ⟨q,m⟩,fun y hy =>
    ⟨k _ _ p ((l _).mp hy).1,k _ _ (j _ ((l _).mp hy).2) q⟩⟩

end IU16411.Top
