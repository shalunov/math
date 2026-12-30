import SharpActualEMSilverSelectors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The literal class itself satisfies the inner ZF clauses. For
partial functional replacement, first separate the actual domain
of the formula and apply marked replacement only there. -/
theorem sharp_actual_em_inner_zf (V : ZFCModel.{0}) (B : V.obj) :
    SharpActualInnerZF V (sharpLiteralConstructible V B) := by
  let I := sharpLiteralConstructible V B
  have tr := sharp_literal_constructible_transitive V B
  refine ⟨tr,(SharpMarkedDomain.empty V B).property,fun _ _ => sharp_marked_pair,
    fun _ => sharp_marked_union,fun _ => sharp_literal_constructible_all_ordinals V B,
    ?_,fun _ => sharp_marked_internal_power,?_,?_,?_⟩
  · intro x y ix iy eq
    exact V.laws.ext _ _ fun z =>
      ⟨fun zx => (eq _ (tr _ _ ix zx)).mp zx,fun zy => (eq _ (tr _ _ iy zy)).mpr zy⟩
  · intro x ix nx
    obtain ⟨y,yx,min⟩ := V.laws.foundation x nx
    exact ⟨y,tr _ _ ix yx,yx,min⟩
  · intro x ix s sc f
    exact sharp_marked_separation V B x ix f s (fun j _ => sc j)
  · intro x ix s sc f unique
    let R (a b : V.obj) := sharpClassSat V.mem I (push b (push a s)) f
    let dom : Formula := .imp (.all (.imp f .bot)) .bot
    obtain ⟨D,id',rd⟩ := sharp_marked_separation V B x ix dom s (fun j _ => sc j)
    have domain (a : V.obj) : V.mem a D ↔ V.mem a x ∧ ∃ b, I b ∧ R a b := by
      refine (rd a).trans (and_congr_right fun _ => ?_)
      change ((∀ b, I b → R a b → False) → False) ↔ _
      exact ⟨fun h => Classical.byContradiction fun n => h fun b ib ab => n ⟨b,ib,ab⟩,
        fun ⟨b,ib,ab⟩ n => n b ib ab⟩
    obtain ⟨Y,iy,ry⟩ := sharp_marked_replacement V B D id' f s (fun j _ => sc j) (by
      intro a ad
      obtain ⟨ax,b,ib,ab⟩ := (domain a).mp ad
      exact ⟨b,ib,ab,fun c ic ac => unique a c b ax ic ib ac ab⟩)
    refine ⟨Y,iy,fun b => (ry b).trans (and_congr_right fun ib => ?_)⟩
    exact ⟨fun ⟨a,ad,ab⟩ => ⟨a,((domain a).mp ad).1,ab⟩,
      fun ⟨a,ax,ab⟩ => ⟨a,(domain a).mpr ⟨ax,b,ib,ab⟩,ab⟩⟩

variable {V : ZFCModel.{0}} {B γ U n f : V.obj}

/-- The ambient omega and each of its internal elements are in the
literal class, with exactly the same successor operation. -/
theorem sharp_actual_em_inner_omega (V : ZFCModel.{0}) (B : V.obj) :
    sharpLiteralConstructible V B V.omega ∧ V.mem V.empty V.omega ∧
      ∀ x, V.mem x V.omega →
        sharpLiteralConstructible V B x ∧ sharpLiteralConstructible V B (V.succ x) ∧
        V.mem (V.succ x) V.omega ∧ ∀ y, sharpLiteralConstructible V B y →
          (V.mem y (V.succ x) ↔ V.mem y x ∨ y = x) :=
  (sharp_actual_em_inner_zf V B).actual_omega

/-- The range need only consist of marked-constructible objects. -/
theorem sharp_actual_em_inner_finite_maps (nw : V.mem n V.omega) (fm : V.Map f n U)
    (vals : ∀ k, V.mem k n → sharpLiteralConstructible V B (V.app f k)) :
    sharpLiteralConstructible V B f :=
  sharp_marked_internal_finite_maps V B U n nw f fm
    (fun k _ e => (map_at fm e) ▸ vals k (pair_domain fm e).1)

/-- The full ambient stock of maps on an internal natural number is
itself in the literal class whenever the codomain is there. -/
theorem sharp_actual_em_inner_finite_stock (nw : V.mem n V.omega)
    (uc : sharpLiteralConstructible V B U) :
    ∃ E, sharpLiteralConstructible V B E ∧ ∀ f, V.mem f E ↔ V.Map f n U := by
  have z := sharp_actual_em_inner_zf V B
  have nc := z.ordinals _ (ord_mem V.omega_ord nw)
  obtain ⟨D,dc,prod⟩ := z.product nc uc
  obtain ⟨K,kc,pow⟩ := z.power _ dc
  obtain ⟨E,ec,read⟩ := (insideDef.isMap z n 0 1 2).cut (s := push n (V.env U))
    z nc kc (inner_push (fun _ => uc) nc)
  refine ⟨E,ec,fun f => (read f).trans ?_⟩
  change (V.mem f K ∧ V.Map f n U) ↔ V.Map f n U
  refine ⟨And.right,fun fm => ⟨(pow _).mpr ⟨?_,?_⟩,fm⟩⟩
  · exact sharp_actual_em_inner_finite_maps nw fm
      (fun k kn => z.transitive _ _ uc (fm.2 k kn).1)
  · intro q qf
    obtain ⟨k,kn,rfl⟩ := fm.1 _ qf
    exact (prod _).mpr ⟨k,_,kn,(fm.2 _ kn).1,rfl⟩

theorem sharp_actual_em_inner_stock (og : V.Ordinal γ) (bg : V.sub B γ) :
    SharpActualInnerZF V (sharpLiteralConstructible V B) ∧
    sharpLiteralConstructible V B B ∧ sharpLiteralConstructible V B V.omega ∧
    ∀ n, V.mem n V.omega → ∀ U, sharpLiteralConstructible V B U →
      ∃ E, sharpLiteralConstructible V B E ∧ ∀ f, V.mem f E ↔ V.Map f n U :=
  ⟨sharp_actual_em_inner_zf V B,sharp_marked_own_parameter og bg,
    (sharp_actual_em_inner_omega V B).1,fun _ nw _ uc => sharp_actual_em_inner_finite_stock nw uc⟩

/-- The omega-domain stock retains exactly the assignments belonging
to the literal class. Every ambient assignment has a representative
there on any prescribed internal finite prefix. -/
theorem sharp_actual_em_inner_env_stock (uc : sharpLiteralConstructible V B U) :
    ∃ E, sharpLiteralConstructible V B E ∧ envStock V (sharpLiteralConstructible V B) U E ∧
      ∀ n, V.mem n V.omega → ∀ f, V.Map f V.omega U →
        ∃ g, V.mem g E ∧ ∀ i, V.mem i n → V.app f i = V.app g i := by
  have z := sharp_actual_em_inner_zf V B
  have wc := z.actual_omega.1
  obtain ⟨D,dc,prod⟩ := z.product wc uc
  obtain ⟨K,kc,pow⟩ := z.power _ dc
  obtain ⟨E,ec,read⟩ := (insideDef.isMap z V.omega 0 1 2).cut (s := push V.omega (V.env U))
    z wc kc (inner_push (fun _ => uc) wc)
  have stock : envStock V (sharpLiteralConstructible V B) U E := by
    intro f
    refine (read f).trans ?_
    change (V.mem f K ∧ V.Map f V.omega U) ↔ _
    refine ⟨fun m => ⟨((pow _).mp m.1).1,m.2⟩,fun ⟨fc,fm⟩ => ⟨(pow _).mpr ⟨fc,?_⟩,fm⟩⟩
    intro q qf
    obtain ⟨k,kw,rfl⟩ := fm.1 _ qf
    exact (prod _).mpr ⟨k,_,kw,(fm.2 _ kw).1,rfl⟩
  refine ⟨E,ec,stock,?_⟩
  intro n nw f fm
  obtain ⟨g,gc,gm,agree⟩ := z.padded uc nw fm
  exact ⟨g,(stock _).mpr ⟨gc,gm⟩,fun i hi =>
    (map_at gm ((agree _ _ hi).mp (fm.2 _ (V.omega_ord.1 _ nw _ hi)).2)).symm⟩

/-- For every internal code, the same inner representative works for
all ambient frames with this carrier and any predicate parameter. -/
theorem sharp_actual_em_inner_code_stock (G : SharpEMDecoder V)
    (uc : sharpLiteralConstructible V B U) :
    ∃ E, sharpLiteralConstructible V B E ∧ envStock V (sharpLiteralConstructible V B) U E ∧
      ∀ c, V.mem c G.C → ∀ f, V.Map f V.omega U → ∃ g, V.mem g E ∧
        ∀ A C F S, sharpEMTicketFrame V A U C F S → (V.atPair S c f ↔ V.atPair S c g) := by
  obtain ⟨E,ec,stock,prefixes⟩ := sharp_actual_em_inner_env_stock uc
  refine ⟨E,ec,stock,?_⟩
  intro c cc f fm
  obtain ⟨n,nw,read⟩ := sharp_actual_em_internal_prefix_decoder G cc
  obtain ⟨g,ge,ag⟩ := prefixes _ nw f fm
  exact ⟨g,ge,fun _ _ _ _ frame => (read _ _ _ _ _ frame).2 _ _ fm ((stock _).mp ge).2 ag⟩

end IU13B2.Dyadic.InternalTree.Loom
