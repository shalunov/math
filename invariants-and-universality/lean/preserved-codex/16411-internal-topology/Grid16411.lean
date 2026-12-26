import Basis16411
import Pointwise16411

/-! Cylinders and the internal initial topology. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {H P : GroupCode M} {t T B S : M.obj}

def Cylinder (M : ZFCModel.{u}) (X i V U : M.obj) :=
  ∀ x, M.mem x U ↔ M.mem x X ∧ Visits M x i V

structure Grid (H P : GroupCode M) (t T B S : M.obj) : Prop where
  point : Pointwise H P
  top : MetrizableSIN H t
  base : Base M P.carrier S B
  span : Span M P.carrier B T
  size : M.AtMost B M.K
  generator : ∀ U, M.mem U S → ∃ i V, M.mem i M.K ∧ M.mem V t ∧ Cylinder M P.carrier i V U
  proj : ∀ i, M.mem i M.K → ∀ V, M.mem V t → ∀ x, M.mem x P.carrier →
    M.mem (M.app x i) V → ∃ W, M.mem W T ∧ M.mem x W ∧ ∀ y, M.mem y W → M.mem (M.app y i) V

theorem cyl {i x U V : M.obj} (p : Pointwise H P) (hi : M.mem i M.K)
    (v : Cylinder M P.carrier i V U) (hx : M.mem x P.carrier) :
    M.mem x U ↔ M.mem (M.app x i) V := by
  rw [v x,visits ((p.carrier x).mp hx) hi]
  exact ⟨And.right,fun h => ⟨hx,h⟩⟩

theorem grid (p : Pointwise H P) (ht : MetrizableSIN H t) (w : WeightLE H t M.K)
    (gch : M.GCH) : ∃ T B S, Grid H P t T B S := by
  obtain ⟨A,a,sub,ref⟩ := basic_section ht.toGroupTopology w
  obtain ⟨S,s⟩ := M.cut (M.power P.carrier) (push M.K (push A (M.env P.carrier)))
    (fun z => ∃ i V, M.mem i (z 1) ∧ M.mem V (z 2) ∧ Cylinder M (z 3) i V (z 0))
    (by unfold Cylinder Visits; sets16410)
  have hs (U) : M.mem U S ↔ M.sub U P.carrier ∧
      ∃ i V, M.mem i M.K ∧ M.mem V A ∧ Cylinder M P.carrier i V U :=
    (s U).trans (and_congr_left' (M.laws.power_spec _ _))
  obtain ⟨B,b⟩ := generate (M := M) (S := S) (X := P.carrier) (fun _ h => ((hs _).mp h).1)
  obtain ⟨T,h⟩ := span M P.carrier B
  obtain ⟨J,j⟩ := M.cartesian M.K A
  obtain ⟨D,d⟩ := M.cartesian M.K M.K
  obtain ⟨r,hr⟩ := M.relate S J (M.env P.carrier) (fun z => ∃ i V,
    z 1 = M.ordered i V ∧ Cylinder M (z 2) i V (z 0)) (by unfold Cylinder Visits; sets16410)
  change M.Rel S J r (fun U e => ∃ i V, e = M.ordered i V ∧ Cylinder M P.carrier i V U) at hr
  have sj : M.AtMost S J := by
    apply disjoint_codes hr
    · intro U u
      obtain ⟨i,V,hi,v,c⟩ := ((hs _).mp u).2
      exact ⟨_,(j _).mpr ⟨i,V,hi,v,rfl⟩,i,V,rfl,c⟩
    · rintro U W _ _ _ _ ⟨i,V,rfl,c⟩ ⟨l,Z,e,k⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact M.laws.ext _ _ fun x => (c x).trans (k x).symm
  have low := ZFCModel.trans sj (ZFCModel.trans (product_bound j d (M.refl_bound _) a)
    (square M.laws.K_spec.1 d))
  refine ⟨T,B,S,p,ht,b,h,b.small low gch,?_,?_⟩
  · intro U u
    obtain ⟨i,V,hi,hv,c⟩ := ((hs _).mp u).2
    exact ⟨i,V,hi,sub V hv,c⟩
  · intro i hi V v x hx hxv
    obtain ⟨W,jw,hxw,k⟩ := ref V v _ (p.ev hx hi) hxv
    obtain ⟨U,hU⟩ := M.cut P.carrier (push i (M.env W))
      (fun z => Visits M (z 0) (z 1) (z 2)) (by unfold Visits; sets16410)
    change Cylinder M P.carrier i W U at hU
    have su : M.sub U P.carrier := fun y hy => ((hU y).mp hy).1
    exact ⟨U,h.opened b _ (b.basic _ ((hs U).mpr ⟨su,i,W,hi,jw,hU⟩)),
      (cyl p hi hU hx).mpr hxw,fun y hy => k _ ((cyl p hi hU (su y hy)).mp hy)⟩

theorem Grid.full (g : Grid H P t T B S) : M.mem P.carrier T := g.span.opened g.base _ g.base.full
theorem Grid.sub (g : Grid H P t T B S) {U : M.obj} (u : M.mem U T) :
    M.sub U P.carrier := ((g.span _).mp u).1
theorem Grid.meet (g : Grid H P t T B S) {U V : M.obj} (u : M.mem U T) (v : M.mem V T) :
    ∃ W, M.mem W T ∧ Meet M U V W := by
  obtain ⟨W,h⟩ := Top.meet M U V
  exact ⟨W,g.span.closed g.base U V W u v h,h⟩

theorem Grid.initial (g : Grid H P t T B S) {G : GroupCode M} {s f : M.obj}
    (hs : GroupTopology G s) (hf : M.Map f G.carrier P.carrier)
    (co : ∀ i, M.mem i M.K → ∀ V, M.mem V t → ∀ x, M.mem x G.carrier →
      M.mem (M.app (M.app f x) i) V → ∃ U, M.mem U s ∧ M.mem x U ∧
        ∀ y, M.mem y U → M.mem (M.app (M.app f y) i) V) :
    ContinuousOn M G.carrier s T f := by
  intro U u x hx e
  obtain ⟨W,w,a,k⟩ := ((g.span U).mp u).2 _ e
  let L (V : M.obj) := M.mem (M.app f x) V → ∃ Z, M.mem Z s ∧ M.mem x Z ∧
    ∀ y, M.mem y Z → Visits M f y V
  obtain ⟨C,c⟩ := M.cut B (push (M.app f x) (push s (push x (M.env f))))
    (fun z => M.mem (z 1) (z 0) → ∃ Z, M.mem Z (z 2) ∧ M.mem (z 3) Z ∧
      ∀ y, M.mem y Z → Visits M (z 4) y (z 0)) (by unfold Visits; sets16410)
  have l (V) (v : M.mem V B) : L V := by
    refine g.base.ind (P := L) c ?_ ?_ ?_ V v
    · exact fun _ => ⟨G.carrier,hs.univ,hx,fun y hy => (visits hf hy).mpr (hf.2 y hy).1⟩
    · intro A hA ha
      obtain ⟨i,V,hi,hv,d⟩ := g.generator A hA
      obtain ⟨Z,hZ,hxZ,b⟩ := co i hi V hv x hx ((cyl g.point hi d (hf.2 x hx).1).mp ha)
      refine ⟨Z,hZ,hxZ,?_⟩
      intro y hy
      have hy' := hs.subsets _ hZ y hy
      exact (visits hf hy').mpr ((cyl g.point hi d (hf.2 y hy').1).mpr (b y hy))
    · intro A D E _ _ m hA hD h
      obtain ⟨Z,hZ,hxZ,b⟩ := hA ((m _).mp h).1
      obtain ⟨Y,hY,hxY,j⟩ := hD ((m _).mp h).2
      obtain ⟨F,hF,n⟩ := meet_open hs hZ hY
      refine ⟨F,hF,(n _).mpr ⟨hxZ,hxY⟩,?_⟩
      intro y hy
      have h' := hs.subsets _ hF _ hy
      exact (visits hf h').mpr ((m _).mpr ⟨(visits hf h').mp (b _ ((n _).mp hy).1),
        (visits hf h').mp (j _ ((n _).mp hy).2)⟩)
  obtain ⟨Z,hZ,hxZ,y⟩ := l W w a
  exact ⟨Z,hZ,hxZ,fun _ hy => k _ ((visits hf (hs.subsets _ hZ _ hy)).mp (y _ hy))⟩

end IU16411.Top
