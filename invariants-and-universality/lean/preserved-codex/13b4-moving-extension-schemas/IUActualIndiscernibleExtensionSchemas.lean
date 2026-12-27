import IUActualIndiscernibleExtensionClosure

/-!
# Reflection and replacement after forcing

The names in an earlier ground form a set in the upper ground. Pair
them with all conditions to obtain the actual earlier extension as one
member of the upper extension. This supplies a bound for witnesses.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open FirstOrder FirstOrder.Language IUActualGroundForcing Mark IndiscernibleClub
universe u
attribute [local instance] structureOnX

variable {W : World.{u}} (P : InternalForcing W.X) (G : Set P.Conditions)
  (hG : Generic P G) {n : ℕ}

include hG in
theorem cut_mem {Y : ZFSet.{u}} (tr : Y.IsTransitive) (c : P.carrier ∈ Y)
    (o : P.orderCode ∈ Y) (hy : Y ∈ W.X) :
    extension (rebase P tr c o) G ∈ extension P G := by
  let C : W.X := ⟨_,P.carrier_mem⟩
  have v := DF.var.{u} (I := Fin 2)
  obtain ⟨s,hs,read⟩ := W.forceSeparate hy ![C] (name_def (v 1) (v 0))
    (φ := HereditaryName P) (fun z => name_iff W P z.property)
  have spec (z : ZFSet.{u}) : z ∈ s ↔ z ∈ Y ∧ HereditaryName P z := by
    constructor
    · exact fun hz => (read z (W.tr.mem_trans hz hs)).mp hz
    · exact fun h => (read z (W.tr.mem_trans h.1 hy)).mpr h
  have hn : HereditaryName P (s.prod P.carrier) := by
    rw [hereditaryName_iff]
    intro z hz
    obtain ⟨x,hx,p,hp,rfl⟩ := ZFSet.mem_prod.mp hz
    exact ⟨x,⟨_,hp⟩,rfl,((spec x).mp hx).2⟩
  refine (mem_extension P G _).mpr ⟨_,W.product hs P.carrier_mem,hn,?_⟩
  apply ZFSet.ext
  intro z
  rw [cut_names,mem_val]
  constructor
  · rintro ⟨x,hx,t,rfl⟩
    obtain ⟨p,hp⟩ := hG.nonempty
    exact ⟨x,p,ZFSet.pair_mem_prod.mpr ⟨(spec x).mpr ⟨hx,t⟩,p.property⟩,hp,rfl⟩
  · rintro ⟨x,p,hx,_,e⟩
    obtain ⟨h,t⟩ := (spec x).mp (ZFSet.pair_mem_prod.mp hx).1
    exact ⟨x,h,t,e⟩

include hG in
theorem reflecting_extension {A : ZFSet.{u}} (ha : A ∈ extension P G)
    (d : extension P G) (v : Fin n → ↥(extension P G)) :
    ∃ Y ∈ extension P G, Y.IsTransitive ∧ d.val ∈ Y ∧ (∀ i, (v i).val ∈ Y) ∧
      A ∈ Y ∧ Elementary A Y A (extension P G) := by
  obtain ⟨t,ht,tn,rfl⟩ := (mem_extension P G _).mp ha
  obtain ⟨x,hx,xn,eq⟩ := (mem_extension P G _).mp d.property
  choose z hz zn ez using fun i => (mem_extension P G _).mp (v i).property
  let params : Fin (n+3) → ↥W.X := Fin.cons ⟨_,P.carrier_mem⟩ (Fin.cons ⟨_,P.order_mem⟩
    (Fin.cons ⟨t,ht⟩ (fun i => ⟨_,hz i⟩)))
  obtain ⟨a,ha,_,x₀,p,el⟩ := W.H.finite_parameter_cut W.inc W.good W.bound W.small ⟨x,hx⟩ params
  let Y := W.level W.A a
  have c : P.carrier ∈ Y := p 0
  have o : P.orderCode ∈ Y := p 1
  have s : t ∈ Y := p 2
  have tr := W.H.transitive W.A a
  let Q := rebase P tr c o
  have below := cut_names P tr c o G
  refine ⟨_,cut_mem P G hG tr c o (W.stage_mem ((lt_add_one a).trans ha)),?_,
    (below _).mpr ⟨_,x₀,xn,eq⟩,?_,(below _).mpr ⟨_,s,tn,rfl⟩,
    generic_elementary P G tr c o el hG ⟨t,ht⟩ s⟩
  · exact fun _ hx _ hz => extension_transitive Q G hx hz
  · intro i
    have m := p i.succ.succ.succ
    simp only [params,Fin.cons_succ] at m
    exact (below _).mpr ⟨_,m,zn i,ez i⟩

include hG in
theorem extension_replacement {A : ZFSet.{u}} (ha : A ∈ extension P G)
    (d : extension P G) (p : Fin n → ↥(extension P G)) (ψ : language.Formula (Fin (n+2))) :
    letI := structureOn A (extension P G)
    (∀ x : extension P G, x.val ∈ d.val →
      ∃! y : extension P G, ψ.Realize (Fin.cons y (Fin.cons x p))) →
    ∃ s : extension P G, ∀ y : extension P G, y.val ∈ s.val ↔
      ∃ x : extension P G, x.val ∈ d.val ∧ ψ.Realize (Fin.cons y (Fin.cons x p)) := by
  let := structureOn A (extension P G)
  intro total
  obtain ⟨Y,hY,tr,hd,hp,_,el⟩ := reflecting_extension P G hG ha d p
  obtain ⟨s,hs,spec⟩ := extension_separation P (Schemas.imageTest ψ) G hG hY ha (Fin.cons d p)
  refine ⟨⟨_,hs⟩,fun y => (spec y).trans ?_⟩
  rw [Schemas.realize_imageTest]
  refine and_iff_right_of_imp ?_
  rintro ⟨x,hx,t⟩
  have early (i : Fin (n+1)) :
      (Fin.cons (α := fun _ => ↥(extension P G)) x p i).val ∈ Y := by
    cases i using Fin.cases with
    | zero => exact tr.mem_trans hx hd
    | succ i => rw [Fin.cons_succ]; exact hp i
  obtain ⟨z,hz,tz⟩ := Schemas.witness el ψ (Fin.cons x p) early ⟨y,t⟩
  exact (total x hx).unique tz t ▸ hz

/-- Literal restriction of the public binary class test across the
generic cut. This does not identify its domain with a relative level. -/
private theorem class_test_transfer {A U Y Z : ZFSet.{u}} (el : Elementary A Y A U)
    (a : Y) {C : Set Ordinal.{u}} {i : Ordinal.{u}} (tail : TailOver A U Z C i)
    (ha : a.val ∈ Z) :
    let up := inner A U classFor.{u} (inclusion el.choose a)
    let low := inner A Y classFor.{u} a
    low = up ∩ Y ∧ Elementary a.val low a.val up ∧ TailOver a.val up Z C i :=
  ⟨(inner_elementary classFor.{u} el el.choose a).1,
    (inner_elementary classFor.{u} el el.choose a).2,
    inner_tail classFor.{u} tail (inclusion el.choose a) ha⟩

include hG in
theorem generic_class_test (t : W.X) (name : HereditaryName P t.val)
    {C : Set Ordinal.{u}} (hc : Club W.κ C) {a : Ordinal.{u}} (ha : a ∈ C)
    (c : P.carrier ∈ W.level W.A a) (o : P.orderCode ∈ W.level W.A a)
    (ht : t.val ∈ W.level W.A a) (el : Elementary W.A (W.level W.A a) W.A W.X)
    (tail : TailOver W.A W.X (W.level W.A a) C a) :
    let Q := rebase P (W.H.transitive W.A a) c o
    let A := val P G t.val
    let Y := extension Q G
    let U := extension P G
    ∃ (s : Y ⊆ U) (x : Y), x.val = A ∧ Y ∈ U ∧
      (∀ i : Ordinal.{u}, i.toZFSet ∈ Y ↔ i < a) ∧
      (∀ i : Ordinal.{u}, i.toZFSet ∈ U ↔ i < W.κ.ord) ∧
      let up := inner A U classFor.{u} (inclusion s x)
      let low := inner A Y classFor.{u} x
      low = up ∩ Y ∧ Elementary A low A up ∧ TailOver A up Y C a := by
  obtain ⟨_,_,_,_,hx,_,ord,elem,moves,_⟩ := forcing_cut P G hG t name hc ha c o ht el tail
  exact ⟨elem.choose,⟨_,hx⟩,rfl,cut_mem P G hG _ c o (W.stage_mem (hc.1 _ ha)),ord,
    upper_ordinals P G hG,class_test_transfer elem ⟨_,hx⟩ moves hx⟩

end IU.CardinalFoundation.Relative.Internal.Forcing
