import IU4101ADBridge
import IU4101CantorSelector
import IU4101FiniteBasis

open IU16410 IU823FO IU4101ADRecoding InvariantsUniversality.Chapter6.InternalJ Classical
noncomputable section
namespace IU4101ChartLift
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj :=
  IU4101ADRecoding.membership M

abbrev Fits {M : Model.{u}} := @IU4101Cantor.Fits M

/-- An actual in-model chart onto a subset of Cantor, with the two
    neighborhood directions for the *specified* raw basis. It is not
    presumed onto all of compact Cantor space. -/
structure Chart (X B G a : M.obj) : Prop where
  graph : IU4102.graph a (IU4102.el X) (IU4102.el G)
  onto : ∀ z, M.mem z G → ∃ x, IU4102.val a x z
  injective : ∀ x y z, IU4102.val a x z → IU4102.val a y z → x = y
  real : M.sub G (cantor M)
  forward : ∀ (x : M.obj) (p : Real M) (w : N M), IU4102.val a x p.v →
    Fits p w → ∃ i : N M, IU4102.row B i.v x ∧
      ∀ (y : M.obj) (q : Real M), IU4102.val a y q.v → IU4102.row B i.v y → Fits q w
  backward : ∀ (x : M.obj) (p : Real M) (i : N M), IU4102.val a x p.v →
    IU4102.row B i.v x → ∃ w : N M, Fits p w ∧
      ∀ (y : M.obj) (q : Real M), IU4102.val a y q.v → Fits q w → IU4102.row B i.v y

def DenseChart (G : M.obj) := ∀ w : N M, ∃ p : Real M, Fits p w ∧ M.mem p.v G

theorem graph_exact (S : M.obj) {P : M.obj → Prop} {f : M.obj → M.obj}
    (df : V (base M) f) (tf : ∀ x, M.mem x S → P (f x)) :
    ∃ g, IU4102.graph g (IU4102.el S) P ∧
      ∀ x y, IU4102.val g x y ↔ M.mem x S ∧ y = f x := by
  obtain ⟨g,h⟩ := replace S ((V.root M).ord df)
  have e (x y : M.obj) : IU4102.val g x y ↔ M.mem x S ∧ y = f x := by
    rw [val_iff]
    change M.mem (M.ordered x y) g ↔ _
    rw [h]
    constructor
    · rintro ⟨z,hz,u⟩
      obtain ⟨rfl,rfl⟩ := op_inj u
      exact ⟨hz,rfl⟩
    · exact fun ⟨hx,hy⟩ => ⟨x,hx,by rw [hy]⟩
  refine ⟨g,⟨?_,?_⟩,e⟩
  · intro p hp
    obtain ⟨x,xS,rfl⟩ := (h p).mp hp
    exact ⟨x,f x,xS,tf x xS,(pair_iff _ _ _).mpr rfl⟩
  · intro x xS
    exact ⟨f x,fun y => (e x y).trans (and_iff_right xS)⟩

theorem read_old {f x y : M.obj} {P Q : M.obj → Prop}
    (g : IU4102.graph f P Q) (e : IU4102.val f x y) : read M f x = y := by
  exact pick_spec ((val_iff _ _ _).mp e) (fun _ p => IU4103.unique g ((val_iff _ _ _).mpr p) e)

theorem legal_read_old {f x : M.obj} {P Q : M.obj → Prop}
    (g : IU4102.graph f P Q) (e : P x) : IU4102.val f x (read M f x) := by
  obtain ⟨y,hy⟩ := IU4103.total g e
  rw [read_old g hy]
  exact hy

private theorem pair_bound {S x y : M.obj} (hx : M.mem x S) (hy : M.mem y S) :
    M.mem (M.ordered x y) (M.power (M.power S)) := by
  apply (M.power_spec _ _).mpr
  intro u hu
  apply (M.power_spec _ _).mpr
  intro t ht
  rcases (M.pair_spec _ _ _).mp hu with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp ht with rfl|rfl <;> exact hx
  · rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
    · exact hx
    · exact hy

def pullRelation (G a b R u v : M.obj) : Prop :=
  (∃ x y, IU4102.val a x u ∧ IU4102.val b y v ∧ IU4102.val R x y) ∨
    (¬ M.mem u G ∧ v = M.empty)

theorem pullRelation_code {u v : Γ → M.obj} (du : V A u) (dv : V A v) (G a b R : M.obj) :
    D A (fun t => pullRelation G a b R (u t) (v t)) := by
  unfold pullRelation
  apply D.or
  · apply D.ex
    apply D.ex
    let x := (V.last A).up
    let y := V.last A.up
    refine (D.congr (p:=fun (t : (Γ × M.obj) × M.obj) => M.atPair a t.1.2 (u t.1.1))
      ((x.ord du.up.up).mem (V.const a)) (fun _ => (val_iff _ _ _).symm)).and ?_
    exact (D.congr (p:=fun (t : (Γ × M.obj) × M.obj) => M.atPair b t.2 (v t.1.1))
      ((y.ord dv.up.up).mem (V.const b)) (fun _ => (val_iff _ _ _).symm)).and
      (D.congr (p:=fun (t : (Γ × M.obj) × M.obj) => M.atPair R t.1.2 t.2)
        ((x.ord y).mem (V.const R)) (fun _ => (val_iff _ _ _).symm))
  · exact (du.mem (V.const G)).neg.and (dv.eq (V.const _))

theorem actual_pull_relation {X B G a Y T H b C c R : M.obj}
    (src : Chart X B G a) (dst : Chart Y T H b)
    (yr : ∀ y, M.mem y Y ↔ IU4102.row C c y)
    (full : IU4101.FullRelation X C c R) :
    ∃ W, IU4101Cantor.Total M W ∧ ∀ u v : Real M,
      M.atPair W u.v v.v ↔ pullRelation G a b R u.v v.v := by
  let K := cantor M
  let v := V.root M
  let d : D (base M) (fun z => ∃ u v, M.mem u K ∧ M.mem v K ∧ z = M.ordered u v ∧
    pullRelation G a b R u v) := by
    apply D.ex
    apply D.ex
    let x := (V.last (base M)).up
    let y := V.last (base M).up
    exact (x.mem (V.const K)).and ((y.mem (V.const K)).and
      ((v.up.up.eq (x.ord y)).and (pullRelation_code x y G a b R)))
  obtain ⟨W,wW⟩ := sep (M.power (M.power K)) d
  have eq (u v : Real M) : M.atPair W u.v v.v ↔ pullRelation G a b R u.v v.v := by
    change M.mem (M.ordered u.v v.v) W ↔ _
    rw [wW]
    constructor
    · rintro ⟨_,x,y,_,_,e,h⟩
      obtain ⟨rfl,rfl⟩ := op_inj e
      exact h
    · intro h
      have hu : M.mem u.v K := (M.power_spec _ _).mpr u.sub
      have hv : M.mem v.v K := (M.power_spec _ _).mpr v.sub
      exact ⟨pair_bound hu hv,u.v,v.v,hu,hv,rfl,h⟩
  have hW : IU4101Cantor.Total M W := by
    intro u
    by_cases hu : M.mem u.v G
    · obtain ⟨x,ax⟩ := src.onto _ hu
      obtain ⟨y,xy⟩ := full.2 x (IU4103.typed src.graph ax).1
      have yY : M.mem y Y := (yr _).mpr (by
        obtain ⟨p,hp,e⟩ := xy
        obtain ⟨x',y',_,h,f⟩ := full.1 p hp
        obtain ⟨_,rfl⟩ := IU4103.pairInj e f
        exact h)
      obtain ⟨v,bv⟩ := IU4103.total dst.graph yY
      let vr : Real M := ⟨v,(M.power_spec _ _).mp (dst.real _ (IU4103.typed dst.graph bv).2)⟩
      exact ⟨vr,(eq u vr).mpr (.inl ⟨x,y,ax,bv,xy⟩)⟩
    · let e : Real M := ⟨M.empty,fun z hz => (M.empty_spec z hz).elim⟩
      exact ⟨e,(eq u e).mpr (.inr ⟨hu,rfl⟩)⟩
  exact ⟨W,hW,eq⟩


/-- Internal preimage; only the specified raw carrier is included. -/
def preimage (X a U : M.obj) :=
  pick M.empty (fun V => ∀ x, M.mem x V ↔ M.mem x X ∧ M.mem (read M a x) U)

theorem preimage_spec (X a U : M.obj) (x : M.obj) :
    M.mem x (preimage X a U) ↔ M.mem x X ∧ M.mem (read M a x) U := by
  obtain ⟨V,h⟩ := sep X (((V.const a).rd (V.root M)).mem (V.const U))
  have e : preimage X a U = V := pick_spec h (fun Y hY => M.ext _ _ fun x => (hY x).trans (h x).symm)
  rw [e,h]

theorem preimage_code {X a U : Γ → M.obj} (dX : V A X) (da : V A a) (dU : V A U) :
    V A (fun t => preimage (X t) (a t) (U t)) := by
  apply V.pick (r:=fun t V => ∀ x, M.mem x V ↔
    M.mem x (X t) ∧ M.mem (read M (a t) x) (U t)) (V.const M.empty)
  apply D.all
  let x := V.last A.up
  exact (x.mem (V.last A).up).iff ((x.mem dX.up.up).and ((da.up.up.rd x).mem dU.up.up))

private theorem cylinder_common (p : Real M) {w u : N M}
    (hw : Fits p w) (hu : Fits p u) : ∃ v, Fits p v ∧
      ∀ q : Real M, Fits q v → Fits q w ∧ Fits q u := by
  let l := plus (lo w) (lo u)
  let v := tab l (bit p)
  have lv : lo v = l := lo_tab _ _
  have e {i : N M} (h : i < l) : IU823FO.bool (look v i) = bit p i := by
    rw [look_tab (bitIn p) h,bit_bool]
  refine ⟨v,fun _ h => (e (lv ▸ h)).symm,fun q h => ⟨fun i hi => ?_,fun i hi => ?_⟩⟩
  · have b : i < l := tll hi (leP _ _)
    exact (h i (lv.symm ▸ b)).trans ((e b).trans (hw i hi))
  · have b : i < l := tll hi (leQ _ _)
    exact (h i (lv.symm ▸ b)).trans ((e b).trans (hu i hi))

/-- Dense open tests in actual Cantor pull back to exactly the
    neighborhood/density predicates the original raw Core requires. -/
theorem preimage_denseOpen {X B G a U : M.obj}
    (ba : IU4101.Basic M.omega X B) (src : Chart X B G a)
    (dense : DenseChart G) (o : IU4101Cantor.DenseOpen M U) :
    (∀ x, M.mem x (preimage X a U) → ∃ i : N M, IU4102.row B i.v x ∧
      ∀ y, IU4102.row B i.v y → M.mem y (preimage X a U)) ∧
    ∀ i : N M, (∃ x, IU4102.row B i.v x) →
      ∃ x, IU4102.row B i.v x ∧ M.mem x (preimage X a U) := by
  have rowX {i x : M.obj} (r : IU4102.row B i x) : M.mem x X := by
    obtain ⟨V,e,h⟩ := r
    exact (IU4103.typed ba.1 e).2 x h
  constructor
  · intro x hx
    obtain ⟨xX,xU⟩ := (preimage_spec X a U x).mp hx
    have ax := legal_read_old src.graph xX
    let p : Real M := ⟨_,(M.power_spec _ _).mp (src.real _ (IU4103.typed src.graph ax).2)⟩
    obtain ⟨w,hp,all⟩ := o.2.1 p xU
    obtain ⟨i,xi,h⟩ := src.forward x p w ax hp
    refine ⟨i,xi,fun y yi => (preimage_spec X a U y).mpr ⟨rowX yi,?_⟩⟩
    have ay := legal_read_old src.graph (rowX yi)
    let q : Real M := ⟨_,(M.power_spec _ _).mp (src.real _ (IU4103.typed src.graph ay).2)⟩
    exact all q (h y q ay yi)
  · rintro i ⟨x,xi⟩
    have ax := legal_read_old src.graph (rowX xi)
    let p : Real M := ⟨_,(M.power_spec _ _).mp (src.real _ (IU4103.typed src.graph ax).2)⟩
    obtain ⟨w,_,all⟩ := src.backward x p i ax xi
    obtain ⟨q,qw,qU⟩ := o.2.2 w
    obtain ⟨v,qv,A⟩ := o.2.1 q qU
    obtain ⟨k,_,K⟩ := cylinder_common q qw qv
    obtain ⟨r,rk,rG⟩ := dense k
    obtain ⟨y,ay⟩ := src.onto _ rG
    obtain ⟨rw,rv⟩ := K r rk
    exact ⟨y,all y r ay rw,(preimage_spec X a U y).mpr ⟨(IU4103.typed src.graph ay).1,
      (read_old src.graph ay).symm ▸ A r rv⟩⟩

/-- Pull back the entire actual countable dense-open bank with one
    model graph, not a list of external choices. -/
theorem preimage_core {X B G a D : M.obj}
    (ba : IU4101.Basic M.omega X B) (src : Chart X B G a)
    (dense : DenseChart G) (core : IU4101Cantor.CodedCore M D) :
    IU4101.Core M.omega X B (preimage X a D) := by
  obtain ⟨_,V,_,vOpen,vCore⟩ := core
  let u : M.obj → M.obj := fun i => preimage X a (read M V i)
  have du : IU823FO.V (base M) u :=
    preimage_code (IU823FO.V.const X) (IU823FO.V.const a) ((IU823FO.V.const V).rd (IU823FO.V.root M))
  obtain ⟨T,g,t⟩ := graph_exact M.omega (P:=fun A : M.obj => IU4102.sub A X) du
    (fun i _ x hx => ((preimage_spec X a (read M V i) x).mp hx).1)
  have rowT (i : N M) (x : M.obj) :
      IU4102.row T i.v x ↔ M.mem x (preimage X a (read M V i.v)) := by
    unfold IU4102.row
    simp only [t,i.ok,true_and,exists_eq_left]
    rfl
  refine ⟨fun x h => ((preimage_spec X a D x).mp h).1,T,g,?_,?_⟩
  · intro k hk
    let i : N M := ⟨k,hk⟩
    have ⟨op,de⟩ := preimage_denseOpen ba src dense (vOpen i)
    constructor
    · intro x hx
      obtain ⟨j,xj,h⟩ := op x ((rowT i x).mp hx)
      exact ⟨j.v,j.ok,xj,fun y hy => (rowT i y).mpr (h y hy)⟩
    · intro j hj hb
      let jr : N M := ⟨j,hj⟩
      obtain ⟨x,xj,h⟩ := de jr hb
      exact ⟨x,xj,(rowT i x).mpr h⟩
  · intro x
    change M.mem x (preimage X a D) ↔ M.mem x X ∧
      ∀ k, M.mem k M.omega → IU4102.row T k x
    rw [preimage_spec,vCore]
    constructor
    · rintro ⟨xX,_,all⟩
      exact ⟨xX,fun k hk => (rowT ⟨k,hk⟩ x).mpr ((preimage_spec X a _ x).mpr ⟨xX,all ⟨k,hk⟩⟩)⟩
    · rintro ⟨xX,all⟩
      have ax := legal_read_old src.graph xX
      exact ⟨xX,src.real _ (IU4103.typed src.graph ax).2,fun i =>
        ((preimage_spec X a _ x).mp ((rowT i x).mp (all i.v i.ok))).2⟩



def backRead (b v : M.obj) :=
  pick M.empty (fun y => M.atPair b y v)

theorem backRead_code {b v : Γ → M.obj} (db : V A b) (dv : V A v) :
    V A (fun t => backRead (b t) (v t)) :=
  V.pick (r:=fun t y => M.atPair (b t) y (v t)) (V.const M.empty)
    (((V.last A).ord dv.up).mem db.up)

/-- Consume true in-model topological charts (not a presumed global
    homeomorphism to all of Cantor). Using actual old AD on the same
    omega, produce the exact original local selection predicate for
    the unaltered FullRelation. No RangeInto or chart is assumed proved. -/
theorem selects_of_charts {X B G a Y T H b C c R : M.obj}
    (ad : @IU4102.AD M.obj (membership M) M.omega)
    (ba : IU4101.Basic M.omega X B)
    (src : Chart X B G a) (dense : DenseChart G)
    (dst : Chart Y T H b)
    (yr : ∀ y, M.mem y Y ↔ IU4102.row C c y)
    (full : IU4101.FullRelation X C c R) :
    IU4101.Selects M.omega X B C c T R := by
  obtain ⟨W,hW,rel⟩ := actual_pull_relation src dst yr full
  obtain ⟨D,F,core,gF,sub,cont⟩ :=
    IU4101Cantor.select_total_cantor M (IU4101ADBridge.paired_AD_of_literal M ad) hW
  let B' := preimage X a D
  let f : M.obj → M.obj := fun x => backRead b (read M F (read M a x))
  have df : V (base M) f :=
    backRead_code (V.const b) ((V.const F).rd ((V.const a).rd (V.root M)))
  have forX (x : M.obj) (hx : M.mem x B') :
      IU4102.val a x (read M a x) ∧ app M.mem F (read M a x) (read M F (read M a x)) ∧
      IU4102.val b (f x) (read M F (read M a x)) ∧ IU4102.val R x (f x) := by
    obtain ⟨hxX,hxD⟩ := (preimage_spec X a D x).mp hx
    have ax := legal_read_old src.graph hxX
    obtain ⟨v,⟨vK,Fv⟩,_⟩ := gF.2 _ hxD
    have fv := read_spec gF Fv
    have xa := (IU4103.typed src.graph ax).2
    let p : Real M := ⟨read M a x,(M.power_spec _ _).mp (src.real _ xa)⟩
    let q : Real M := ⟨v,(M.power_spec _ _).mp vK⟩
    rcases (rel p q).mp (sub _ _ Fv) with ⟨x',y,ax',by',h⟩|⟨no,_⟩
    · have e : x' = x := src.injective _ _ _ ax' ax
      subst x'
      have eq : backRead b q.v = y := pick_spec ((val_iff _ _ _).mp by')
        (fun z hz => dst.injective _ _ _ ((val_iff _ _ _).mpr hz) by')
      refine ⟨ax,?_⟩
      change app M.mem F p.v (read M F p.v) ∧
        IU4102.val b (backRead b (read M F p.v)) (read M F p.v) ∧
        IU4102.val R x (backRead b (read M F p.v))
      rw [fv,show v = q.v by rfl,eq]
      exact ⟨Fv,by',h⟩
    · exact (no xa).elim
  obtain ⟨s,gs,es⟩ := graph_exact B' df (fun x hx => (yr _).mp
    ((IU4103.typed dst.graph (forX x hx).2.2.1).1))
  refine ⟨B',s,preimage_core ba src dense core,gs,?_,?_⟩
  · intro x y k xy hk ky
    obtain ⟨hx,rfl⟩ := (es x y).mp xy
    let k' : N M := ⟨k,hk⟩
    obtain ⟨ax,fx,bx,_⟩ := forX x hx
    let p : Real M := ⟨_,(M.power_spec _ _).mp (src.real _ (IU4103.typed src.graph ax).2)⟩
    let q : Real M := ⟨_,(M.power_spec _ _).mp (dst.real _ (IU4103.typed dst.graph bx).2)⟩
    obtain ⟨j,qj,hj⟩ := dst.backward (f x) q k' bx ky
    obtain ⟨w,pw,hw⟩ := cont p q ((preimage_spec X a D x).mp hx).2 fx j qj
    obtain ⟨i,xi,hi⟩ := src.forward x p w ax pw
    refine ⟨i.v,i.ok,xi,fun u v uv ui => ?_⟩
    obtain ⟨hu,rfl⟩ := (es u v).mp uv
    obtain ⟨au,fu,bu,_⟩ := forX u hu
    let p' : Real M := ⟨_,(M.power_spec _ _).mp (src.real _ (IU4103.typed src.graph au).2)⟩
    let q' : Real M := ⟨_,(M.power_spec _ _).mp (dst.real _ (IU4103.typed dst.graph bu).2)⟩
    exact hj (f u) q' bu (hw p' q' ((preimage_spec X a D u).mp hu).2 fu (hi u p' au ui))
  · intro x y e
    obtain ⟨hx,rfl⟩ := (es x y).mp e
    exact (forX x hx).2.2.2


end IU4101ChartLift
