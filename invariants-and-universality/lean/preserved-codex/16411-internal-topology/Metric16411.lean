import Uniform16411

/-! First countability, separation and the group laws for the quotient topology. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s u X m e n q t i : M.obj}

theorem Uniform.group (a : Uniform G s u X m e n q t) : GroupTopology a.raw.group t := by
  have h := a.scale
  have r := a.raw
  refine ⟨fun _ v => ((a.opens _).mp v).1, (a.opens _).mpr ⟨empty_sub M _,fun _ v =>
    (M.laws.empty_spec _ v).elim⟩, (a.opens _).mpr ⟨fun _ v => v, fun _ _ =>
      ⟨_,zero M,fun y _ => (r.graph.2 _ y.property).1⟩⟩,?_,?_,?_,?_⟩
  · intro F f
    apply (a.opens _).mpr
    constructor
    · intro x hx
      obtain ⟨U,v,k⟩ := (M.laws.union_spec _ _).mp hx
      exact ((a.opens _).mp (f _ v)).1 _ k
    · intro x hx
      obtain ⟨U,v,k⟩ := (M.laws.union_spec _ _).mp hx
      obtain ⟨j,hj,b⟩ := ((a.opens U).mp (f _ v)).2 x k
      exact ⟨j,hj,fun y e => (M.laws.union_spec _ _).mpr ⟨U,v,b y e⟩⟩
  · intro U V W hu hv d
    refine (a.opens _).mpr ⟨fun x l => ((a.opens U).mp hu).1 _ ((d x).mp l).1,?_⟩
    intro x hx
    obtain ⟨l,hl,b⟩ := ((a.opens U).mp hu).2 x ((d _).mp hx).1
    obtain ⟨j,hj,c⟩ := ((a.opens V).mp hv).2 x ((d _).mp hx).2
    obtain ⟨k,hk,p,o⟩ := h.common hl hj
    exact ⟨k,hk,fun y e => (d _).mpr ⟨b y (e.mono p),c y (e.mono o)⟩⟩
  · intro x y hx hy U hu f
    obtain ⟨l,rfl⟩ := r.lift hx
    obtain ⟨j,rfl⟩ := r.lift hy
    have eq (x y : Pt G) : a.raw.group.prod (valQ q x) (valQ q y) = valQ q (x*y) := (r.mul x y).symm
    rw [eq] at f
    obtain ⟨i,hi,b⟩ := ((a.opens U).mp hu).2 (l*j) f
    obtain ⟨V,_,v,p,k⟩ := a.win (x := l) (nextN hi)
    obtain ⟨W,_,w,o,d⟩ := a.win (x := j) (nextN hi)
    refine ⟨V,W,v,w,p,o,?_⟩
    intro z z' hz hz'
    obtain ⟨x,rfl⟩ := r.lift (((a.opens V).mp v).1 _ hz)
    obtain ⟨y,rfl⟩ := r.lift (((a.opens W).mp w).1 _ hz')
    rw [eq]
    exact b _ (h.tri hi (h.right (nextN hi) (k x hz) j) ((d y hz').left x))
  · intro x hx U hu f
    obtain ⟨l,rfl⟩ := r.lift hx
    have eq (x : Pt G) : a.raw.group.inverse (valQ q x) = valQ q x⁻¹ := (r.inv x).symm
    rw [eq] at f
    obtain ⟨i,hi,b⟩ := ((a.opens U).mp hu).2 l⁻¹ f
    obtain ⟨V,_,v,p,k⟩ := a.win (x := l) hi
    refine ⟨V,v,p,?_⟩
    intro z hz
    obtain ⟨x,rfl⟩ := r.lift (((a.opens V).mp v).1 _ hz)
    rw [eq]
    exact b _ (h.flip hi (k x hz))

theorem Uniform.first (a : Uniform G s u X m e n q t) (x : Pt G) :
    ∃ R, ∀ U, M.mem U t → M.mem (valQ q x) U → Refines M t R M.omega (valQ q x) U := by
  obtain ⟨R,r⟩ := M.relate X M.omega
    (push u (push G.carrier (push G.mul (push G.inv (push q (M.env x.val))))))
    (fun z => ∃ V, M.atPair (z 2) (z 1) V ∧
      BallP M (z 3) (z 4) (z 5) (z 2) (z 6) (z 7) V (z 0))
    (by unfold BallP Close Half Mult; sets16410)
  change M.Rel X M.omega R (fun p i => ∃ V, M.atPair u i V ∧
    BallP M G.carrier G.mul G.inv u q x.val V p) at r
  refine ⟨R,?_⟩
  intro U v e
  obtain ⟨j,hj,k⟩ := ((a.opens _).mp v).2 _ e
  obtain ⟨D,w,d,l,b⟩ := a.win (x := x) hj
  have sub := ((a.opens _).mp d).1
  refine ⟨j,D,hj,d,l,?_,?_⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := a.raw.lift (sub _ hy)
    exact k _ (b _ hy)
  · intro y
    constructor
    · intro hy
      exact (r.2 _ _ (sub _ hy) hj).mpr ⟨_,(a.scale.graph.2 _ hj).2,(w y).mp hy⟩
    · intro hy
      obtain ⟨V,p,q'⟩ := rat r hy
      rw [← map_at a.scale.graph p] at q'
      exact (w _).mpr q'

theorem Uniform.metric (a : Uniform G s u X m e n q t) : MetrizableSIN a.raw.group t := by
  have r := a.raw
  have h := a.scale
  refine ⟨a.group,?_,?_,?_⟩
  · intro l j hl hj ne
    obtain ⟨x,rfl⟩ := r.lift hl
    obtain ⟨y,rfl⟩ := r.lift hj
    obtain ⟨i,hi,p⟩ : ∃ i, M.mem i M.omega ∧ ¬Near (M.app u i) x y := by
      by_contra f
      exact ne ((r.ker _ _).mpr (fun i hi => Classical.byContradiction fun q => f ⟨i,hi,q⟩))
    obtain ⟨V,_,v,e,k⟩ := a.win (x := x) (nextN hi)
    obtain ⟨W,_,w,e',b⟩ := a.win (x := y) (nextN hi)
    refine ⟨V,W,v,w,e,e',?_⟩
    intro z hz hz'
    obtain ⟨f,rfl⟩ := r.lift (((a.opens _).mp v).1 _ hz)
    exact p (h.tri hi (k f hz) (b f hz').symm)
  · intro l hl
    obtain ⟨x,rfl⟩ := r.lift hl
    exact a.first x
  · intro U hu f
    have id : a.raw.group.id = valQ q (1 : Pt G) := r.unit.symm
    rw [id] at f ⊢
    obtain ⟨i,hi,b⟩ := ((a.opens _).mp hu).2 1 f
    obtain ⟨V,c,v,e,k⟩ := a.win (x := 1) hi
    have sub := ((a.opens _).mp v).1
    refine ⟨V,v,e,?_,?_⟩
    · intro l hl
      obtain ⟨x,rfl⟩ := r.lift (sub _ hl)
      exact b x (k x hl)
    · intro l j hl hj
      obtain ⟨g,rfl⟩ := r.lift hl
      obtain ⟨x,rfl⟩ := r.lift (sub _ hj)
      have eq (z y : Pt G) : a.raw.group.prod (valQ q z) (valQ q y) = valQ q (z*y) :=
        (r.mul _ _).symm
      have inv : a.raw.group.inverse (valQ q g) = valQ q g⁻¹ := (r.inv g).symm
      rw [eq,inv,eq]
      apply (c _).mpr
      apply (r.ball (x := 1) (y := g*x*g⁻¹) h).mpr
      obtain ⟨j,hj,b⟩ := (r.ball (x := 1) (y := x) h).mp ((c _).mp hj)
      refine ⟨j,hj,?_⟩
      intro z hz
      have d := h.right hj (hz.left g⁻¹) g
      rw [← mul_assoc g⁻¹,inv_mul_cancel_left,mul_assoc x,inv_mul_cancel,mul_one] at d
      have o := h.right hi ((b _ d).left g) g⁻¹
      rw [mul_one,mul_inv_cancel,← mul_assoc g, mul_inv_cancel_left,mul_assoc z,
        mul_inv_cancel,mul_one] at o
      exact o

end IU16411.Top
