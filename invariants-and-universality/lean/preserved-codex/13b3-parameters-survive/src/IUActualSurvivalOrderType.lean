import IUActualSurvivalIndex

/-!
# Arbitrary internally well-ordered sets

The minimum condition is imposed only on subsets which occur in the
transitive world. Uniqueness of the indices uses set foundation. Applying
the minimum condition to the separated set of points with no index
then establishes totality without assuming external well-foundedness.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative ZFSet
universe u

/-- The strict order on the actual domain, with the minimum test internal.
Only pairs on the domain are consulted. -/
structure InternalWellOrder (X D E : ZFSet.{u}) : Prop where
  irrefl : ∀ x ∈ D, pair x x ∉ E
  trans : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, pair x y ∈ E → pair y z ∈ E → pair x z ∈ E
  total : ∀ x ∈ D, ∀ y ∈ D, pair x y ∉ E → pair y x ∉ E → x = y
  least : ∀ T ∈ X, T ⊆ D → T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, pair y x ∉ E

namespace Inner
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

/-- A partial computation on the supplied relation. Unlike the
enumeration of conditions, the point is the first coordinate here. -/
def orderRules (D E F : ZFSet.{u}) : Prop :=
  ∀ x i : W.X, ZFSet.pair x.val i.val ∈ F →
    (∀ y : W.X, y.val ∈ D → ZFSet.pair y.val x.val ∈ E → ∃ j : W.X, ZFSet.pair y.val j.val ∈ F) ∧
    ∀ j : W.X, j.val ∈ i.val ↔
      ∃ y : W.X, y.val ∈ D ∧ ZFSet.pair y.val x.val ∈ E ∧ ZFSet.pair y.val j.val ∈ F

def placed (D E x i : ZFSet.{u}) : Prop :=
  ∃ F : W.X, W.orderRules D E F.val ∧ ZFSet.pair x i ∈ F.val

def orderCell (D E x z : ZFSet.{u}) : Prop :=
  ∃ i : W.X, W.placed D E x i.val ∧ z = ZFSet.pair x i.val

end World

namespace DP
variable {I : Type} {D E F x i z : Fn.{u} I}

theorem orderRules (hd : DF D) (he : DF E) (hf : DF F) :
    DP (I := I) (fun W v => W.orderRules (D W v) (E W v) (F W v)) := by
  have a := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have c := ((y.mem hd.up.up.up).imp (((y.pair a.up).mem he.up.up.up).imp
    ((y.up.pair j).mem hf.up.up.up.up).ex)).all
  have r := ((y.mem b.up).iff ((j.mem hd.up.up.up.up).and
    (((j.pair a.up.up).mem he.up.up.up.up).and ((j.pair y.up).mem hf.up.up.up.up))).ex).all
  exact (((a.pair b).mem hf.up.up).imp (c.and r)).all.all

theorem placed (hd : DF D) (he : DF E) (hx : DF x) (hi : DF i) :
    DP (I := I) (fun W v => W.placed (D W v) (E W v) (x W v) (i W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((orderRules hd.up he.up g).and ((hx.up.pair hi.up).mem g)).ex

theorem orderCell (hd : DF D) (he : DF E) (hx : DF x) (hz : DF z) :
    DP (I := I) (fun W v => W.orderCell (D W v) (E W v) (x W v) (z W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((placed hd.up he.up hx.up j).and (hz.up.eq (hx.up.pair j))).ex

end DP

namespace World
variable (W : World.{u}) {D E : W.X}

/-- Induct on the first proposed index, never on the input order. -/
theorem placed_unique (x i j : W.X)
    (a : W.placed D.val E.val x.val i.val) (b : W.placed D.val E.val x.val j.val) : i = j := by
  induction i using (InvImage.wf (fun z : W.X => z.val) ZFSet.mem_wf).induction
      generalizing x j with
  | h i ih =>
    obtain ⟨F,f,hf⟩ := a
    obtain ⟨G,g,hg⟩ := b
    obtain ⟨df,rf⟩ := f x i hf
    obtain ⟨dg,rg⟩ := g x j hg
    apply Subtype.ext
    apply W.ext_in_X i.prop j.prop
    intro z
    constructor
    · intro hz
      obtain ⟨y,hy,t,p⟩ := (rf z).mp hz
      obtain ⟨w,q⟩ := dg y hy t
      have e := ih z hz y w ⟨F,f,p⟩ ⟨G,g,q⟩
      exact (rg z).mpr ⟨y,hy,t,by rw [e]; exact q⟩
    · intro hz
      obtain ⟨y,hy,t,p⟩ := (rg z).mp hz
      obtain ⟨w,q⟩ := df y hy t
      have hw := (rf w).mpr ⟨y,hy,t,q⟩
      have e := ih w hw y z ⟨F,f,q⟩ ⟨G,g,p⟩
      exact e ▸ hw

theorem placed_read (x i : W.X) (a : W.placed D.val E.val x.val i.val) (j : W.X) :
    j.val ∈ i.val ↔ ∃ y : W.X,
      y.val ∈ D.val ∧ ZFSet.pair y.val x.val ∈ E.val ∧ W.placed D.val E.val y.val j.val := by
  obtain ⟨F,f,h⟩ := a
  obtain ⟨d,r⟩ := f x i h
  rw [r j]
  constructor
  · exact fun ⟨y,hy,t,p⟩ => ⟨y,hy,t,F,f,p⟩
  · rintro ⟨y,hy,t,p⟩
    obtain ⟨w,q⟩ := d y hy t
    obtain rfl := W.placed_unique y j w p ⟨F,f,q⟩
    exact ⟨y,hy,t,q⟩

theorem order_collect (T : W.X)
    (total : ∀ x : W.X, x.val ∈ T.val → ∃ i : W.X, W.placed D.val E.val x.val i.val) :
    ∃ V F : W.X, F.val ⊆ ZFSet.prod T.val V.val ∧
      (∀ i : W.X, i.val ∈ V.val ↔ ∃ x : W.X, x.val ∈ T.val ∧ W.placed D.val E.val x.val i.val) ∧
      (∀ x i : W.X, ZFSet.pair x.val i.val ∈ F.val ↔
        x.val ∈ T.val ∧ W.placed D.val E.val x.val i.val) := by
  have a := DF.var.{u} (I := Fin 4)
  obtain ⟨φ,f⟩ := DP.placed (a 2) (a 3) (a 1) (a 0)
  obtain ⟨ψ,g⟩ := DP.orderCell (a 2) (a 3) (a 1) (a 0)
  have r (i x : W.X) : φ.Realize (Fin.cons i (Fin.cons x ![D,E])) ↔
      W.placed D.val E.val x.val i.val := f W _
  have s (z x : W.X) : ψ.Realize (Fin.cons z (Fin.cons x ![D,E])) ↔
      W.orderCell D.val E.val x.val z.val := g W _
  obtain ⟨V,hV⟩ := W.functional_replacement T ![D,E] φ (by
    intro x hx
    obtain ⟨i,h⟩ := total x hx
    exact ⟨i,(r i x).mpr h,fun j k => W.placed_unique x j i ((r j x).mp k) h⟩)
  obtain ⟨F,hF⟩ := W.functional_replacement T ![D,E] ψ (by
    intro x hx
    obtain ⟨i,h⟩ := total x hx
    refine ⟨⟨_,W.pair x.prop i.prop⟩,(s _ x).mpr ⟨i,h,rfl⟩,?_⟩
    intro z hz
    obtain ⟨j,k,e⟩ := (s z x).mp hz
    obtain rfl := W.placed_unique x j i k h
    exact Subtype.ext e)
  refine ⟨V,F,?_,fun i => (hV i).trans (exists_congr fun x => and_congr_right fun _ => r i x),?_⟩
  · intro z hz
    let b : W.X := ⟨_,W.tr.mem_trans hz F.prop⟩
    obtain ⟨x,hx,h⟩ := (hF b).mp hz
    obtain ⟨i,k,e⟩ := (s b x).mp h
    exact mem_prod.mpr ⟨_,hx,_,(hV i).mpr ⟨x,hx,(r i x).mpr k⟩,e⟩
  intro x i
  let z : W.X := ⟨_,W.pair x.prop i.prop⟩
  refine (hF z).trans ?_
  constructor
  · rintro ⟨y,hy,hy'⟩
    obtain ⟨j,k,e⟩ := (s z y).mp hy'
    obtain ⟨l,m⟩ := ZFSet.pair_inj.mp e
    exact ⟨l.symm ▸ hy,by rw [l,m]; exact k⟩
  · exact fun ⟨h,k⟩ => ⟨x,h,(s z x).mpr ⟨i,k,rfl⟩⟩

variable (wo : InternalWellOrder W.X D.val E.val)
include wo

/-- All predecessors have indices, so their set is the next index. -/
theorem placed_step (x : W.X) (hx : x.val ∈ D.val)
    (ih : ∀ y : W.X, y.val ∈ D.val → ZFSet.pair y.val x.val ∈ E.val →
      ∃ j : W.X, W.placed D.val E.val y.val j.val) :
    ∃ i : W.X, W.placed D.val E.val x.val i.val := by
  have a := DF.var.{u} (I := Fin 3)
  obtain ⟨φ,f⟩ := ((a 0).pair (a 1)).mem (a 2)
  obtain ⟨T,hT⟩ := W.separation D ![x,E] φ
  have sect (y : W.X) : y.val ∈ T.val ↔ y.val ∈ D.val ∧ ZFSet.pair y.val x.val ∈ E.val :=
    (hT y).trans (and_congr_right fun _ => f W (Fin.cons y ![x,E]))
  have total (y : W.X) (hy : y.val ∈ T.val) := ih y ((sect y).mp hy).1 ((sect y).mp hy).2
  obtain ⟨V,F,_,hV,hF⟩ := W.order_collect T total
  let G : W.X := ⟨_,W.ins (W.pair x.prop V.prop) F.prop⟩
  have lower (z j : W.X) (hz : z.val ∈ T.val) :
      ZFSet.pair z.val j.val ∈ G.val ↔ W.placed D.val E.val z.val j.val := by
    have n : z.val ≠ x.val := by
      have t := ((sect z).mp hz).2
      intro e
      rw [e] at t
      exact wo.irrefl _ hx t
    rw [show G.val = insert (ZFSet.pair x.val V.val) F.val from rfl, mem_insert_iff,
      or_iff_right (fun e => n (ZFSet.pair_inj.mp e).1), hF, and_iff_right hz]
  refine ⟨V,G,?_,mem_insert _ _⟩
  intro y i hi
  have read : (∀ z : W.X, z.val ∈ D.val → ZFSet.pair z.val y.val ∈ E.val → z.val ∈ T.val) ∧
      (∀ j : W.X, j.val ∈ i.val ↔ ∃ z : W.X,
        z.val ∈ D.val ∧ ZFSet.pair z.val y.val ∈ E.val ∧ W.placed D.val E.val z.val j.val) := by
    rcases mem_insert_iff.mp hi with e|h
    · obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp e
      obtain rfl : i = V := Subtype.ext e₂
      obtain rfl : y = x := Subtype.ext e₁
      refine ⟨fun z hz t => (sect z).mpr ⟨hz,t⟩,fun j => (hV j).trans ?_⟩
      exact exists_congr fun z => by rw [sect, and_assoc]
    · obtain ⟨hy,r⟩ := (hF y i).mp h
      obtain ⟨dy,yx⟩ := (sect y).mp hy
      exact ⟨fun z hz t => (sect z).mpr ⟨hz,wo.trans _ hz _ dy _ hx t yx⟩,
        W.placed_read y i r⟩
  constructor
  · intro z hz t
    have k := read.1 z hz t
    obtain ⟨j,g⟩ := total z k
    exact ⟨j,(lower z j k).mpr g⟩
  · intro j
    exact (read.2 j).trans (exists_congr fun z => and_congr_right fun hz =>
      and_congr_right fun t => (lower z j (read.1 z hz t)).symm)

/-- This is the sole use of minimality, and the set to which it applies
is produced by first-order Separation in the given world. -/
theorem placed_total (x : W.X) (hx : x.val ∈ D.val) :
    ∃ i : W.X, W.placed D.val E.val x.val i.val := by
  have a := DF.var.{u} (I := Fin 3)
  have i := DF.var.{u} (I := Fin 3 ⊕ Fin 1) (.inr 0)
  obtain ⟨φ,f⟩ := (DP.placed (a 1).up (a 2).up (a 0).up i).ex.neg
  obtain ⟨T,hT⟩ := W.separation D ![D,E] φ
  have bad (y : W.X) : y.val ∈ T.val ↔ y.val ∈ D.val ∧ ¬∃ j : W.X, W.placed D.val E.val y.val j.val :=
    (hT y).trans (and_congr_right fun _ => f W (Fin.cons y ![D,E]))
  have sub : T.val ⊆ D.val := fun _ h => ((bad ⟨_,W.tr.mem_trans h T.prop⟩).mp h).1
  by_contra k
  obtain ⟨z,hz,h⟩ := wo.least _ T.prop sub (nonempty_of_mem ((bad x).mpr ⟨hx,k⟩))
  let u : W.X := ⟨_,W.tr.mem_trans hz T.prop⟩
  apply ((bad u).mp hz).2
  apply W.placed_step wo u (sub hz)
  intro y hy e
  by_contra m
  exact h _ ((bad y).mpr ⟨hy,m⟩) e

theorem placed_inj (x y i : W.X) (hx : x.val ∈ D.val) (hy : y.val ∈ D.val)
    (a : W.placed D.val E.val x.val i.val) (b : W.placed D.val E.val y.val i.val) : x = y := by
  apply Subtype.ext
  apply wo.total _ hx _ hy
  · exact fun t => mem_irrefl _ ((W.placed_read y i b i).mpr ⟨x,hx,t,a⟩)
  · exact fun t => mem_irrefl _ ((W.placed_read x i a i).mpr ⟨y,hy,t,b⟩)

theorem placed_transitive (x i : W.X) (hx : x.val ∈ D.val) (a : W.placed D.val E.val x.val i.val) :
    i.val.IsTransitive := by
  intro j hj k hk
  let v : W.X := ⟨_,W.tr.mem_trans hj i.prop⟩
  let w : W.X := ⟨_,W.tr.mem_trans hk v.prop⟩
  obtain ⟨y,hy,t,b⟩ := (W.placed_read x i a v).mp hj
  obtain ⟨z,hz,u,c⟩ := (W.placed_read y v b w).mp hk
  exact (W.placed_read x i a w).mpr ⟨z,hz,wo.trans _ hz _ hy _ hx u t,c⟩

/-- The order type itself, the graph, and every index live in the world. -/
theorem order_collapse :
    ∃ δ < W.θ, ∃ F ∈ W.X, IsFunc D.val δ.toZFSet F ∧
      (∀ i ∈ δ.toZFSet, ∃ x ∈ D.val, ZFSet.pair x i ∈ F) ∧
      ∀ x i y j, ZFSet.pair x i ∈ F → ZFSet.pair y j ∈ F →
        (ZFSet.pair x y ∈ E.val ↔ i ∈ j) := by
  obtain ⟨V,F,sub,hV,hF⟩ := W.order_collect D (W.placed_total wo)
  have ord : V.val.IsOrdinal := by
    apply isOrdinal_iff_forall_mem_isTransitive.mpr
    constructor
    · intro i hi j hj
      let v : W.X := ⟨_,W.tr.mem_trans hi V.prop⟩
      let w : W.X := ⟨_,W.tr.mem_trans hj v.prop⟩
      obtain ⟨x,_,a⟩ := (hV v).mp hi
      obtain ⟨y,hy,_,b⟩ := (W.placed_read x v a w).mp hj
      exact (hV w).mpr ⟨y,hy,b⟩
    · intro i hi
      let v : W.X := ⟨_,W.tr.mem_trans hi V.prop⟩
      obtain ⟨x,hx,a⟩ := (hV v).mp hi
      exact W.placed_transitive wo x v hx a
  refine ⟨_,W.rank_lt V ord,_,F.prop,?_⟩
  rw [ord.toZFSet_rank_eq]
  refine ⟨⟨sub,?_⟩,?_,?_⟩
  · intro x hx
    let u : W.X := ⟨_,W.tr.mem_trans hx D.prop⟩
    obtain ⟨i,a⟩ := W.placed_total wo u hx
    refine ⟨_,(hF u i).mpr ⟨hx,a⟩,?_⟩
    intro j hj
    let v : W.X := ⟨_,W.tr.mem_trans (pair_mem_prod.mp (sub hj)).2 V.prop⟩
    exact congrArg (fun z : W.X => z.val) (W.placed_unique u v i ((hF u v).mp hj).2 a)
  · intro i hi
    let v : W.X := ⟨_,W.tr.mem_trans hi V.prop⟩
    obtain ⟨x,hx,a⟩ := (hV v).mp hi
    exact ⟨_,hx,(hF x v).mpr ⟨hx,a⟩⟩
  · intro x i y j e g
    obtain ⟨hx,hi⟩ := W.coords (W.tr.mem_trans e F.prop)
    obtain ⟨hy,hj⟩ := W.coords (W.tr.mem_trans g F.prop)
    let u : W.X := ⟨x,hx⟩
    let v : W.X := ⟨i,hi⟩
    let w : W.X := ⟨y,hy⟩
    let t : W.X := ⟨j,hj⟩
    obtain ⟨a,k⟩ := (hF u v).mp e
    obtain ⟨_,l⟩ := (hF w t).mp g
    constructor
    · exact fun r => (W.placed_read w t l v).mpr ⟨u,a,r,k⟩
    · intro r
      obtain ⟨z,hz,p,q⟩ := (W.placed_read w t l v).mp r
      obtain rfl := W.placed_inj wo u z v a hz k q
      exact p

end World
end Inner

/-- A genuine external well-order in particular passes the internal test. -/
theorem InternalWellOrder.of_isWellOrder {X D E : ZFSet.{u}}
    (h : IsWellOrder ↥D (fun x y => ZFSet.pair x.val y.val ∈ E)) : InternalWellOrder X D E := by
  let r := fun x y : D => ZFSet.pair x.val y.val ∈ E
  let : IsWellOrder ↥D r := h
  refine ⟨fun x hx => irrefl_of r ⟨x,hx⟩,
    fun x hx y hy z hz => trans_of r (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) (c := ⟨z,hz⟩),?_,?_⟩
  · intro x hx y hy p q
    exact congrArg (fun z : D => z.val)
      (h.toTrichotomous.trichotomous ⟨x,hx⟩ ⟨y,hy⟩ p q)
  · intro T _ sub ht
    obtain ⟨x,hx⟩ := ht
    obtain ⟨y,hy,least⟩ := h.wf.has_min {z : D | z.val ∈ T} ⟨⟨x,sub hx⟩,hx⟩
    exact ⟨_,hy,fun z hz => least ⟨z,sub hz⟩ hz⟩

namespace Inner.World
variable (W : Inner.World.{u}) {D E : ZFSet.{u}}
  (hD : D ∈ W.X) (hE : E ∈ W.X) (wo : InternalWellOrder W.X D E)
include hD hE wo

/-- Exact order isomorphism, including the empty order. The underlying
graph sends each original domain member to the ordinal of its position. -/
theorem orderType :
    ∃ δ < W.θ, ∃ f : ↥D ≃ δ.ToType,
      (∀ x y : D, ZFSet.pair x.val y.val ∈ E ↔ f x < f y) ∧
      ∃ F ∈ W.X, IsFunc D δ.toZFSet F ∧
        ∀ x : D, ∀ i, ZFSet.pair x.val i ∈ F ↔ (f x : Ordinal).toZFSet = i := by
  obtain ⟨δ,hδ,F,hF,hf,surj,cmp⟩ :=
    W.order_collapse (D := ⟨_,hD⟩) (E := ⟨_,hE⟩) wo
  have pos (x : D) : ∃ i : Set.Iio δ, ZFSet.pair x.val i.val.toZFSet ∈ F := by
    obtain ⟨i,hi,_⟩ := hf.2 _ x.prop
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (hf.1 hi)).2
    exact ⟨⟨a,ha⟩,hi⟩
  choose g hg using pos
  have rel (x y : D) : ZFSet.pair x.val y.val ∈ E ↔ g x < g y :=
    (cmp _ _ _ _ (hg x) (hg y)).trans Ordinal.toZFSet_mem_toZFSet_iff
  have bij : Function.Bijective g := by
    constructor
    · intro x y t
      exact Subtype.ext (wo.total _ x.prop _ y.prop
        (fun e => t.not_lt ((rel x y).mp e)) (fun e => t.symm.not_lt ((rel y x).mp e)))
    · intro i
      obtain ⟨x,hx,e⟩ := surj _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.prop)
      exact ⟨⟨x,hx⟩,Subtype.ext (Ordinal.toZFSet_injective
        ((hf.2 x hx).unique (hg ⟨x,hx⟩) e))⟩
  let f := (Equiv.ofBijective g bij).trans (@Ordinal.ToType.mk δ).toEquiv
  refine ⟨δ,hδ,f,?_,F,hF,hf,?_⟩
  · exact fun x y => (rel x y).trans Ordinal.ToType.mk.lt_iff_lt.symm
  · intro x i
    have e : (f x : Ordinal) = (g x).val :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply (g x))
    rw [e]
    exact ⟨fun t => (hf.2 _ x.prop).unique (hg x) t,fun t => t ▸ hg x⟩

theorem order_wf : WellFounded (fun x y : D => ZFSet.pair x.val y.val ∈ E) := by
  obtain ⟨δ,_,f,h,_⟩ := W.orderType hD hE wo
  refine Subrelation.wf ?_ (InvImage.wf f wellFounded_lt)
  intro x y t
  exact (h x y).mp t

end Inner.World

end IU.CardinalFoundation.Survival
