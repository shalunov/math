import IUActualSurvivalSyntax
import IUActualRelativeLevelSchemas

/-! Elementary cuts cofinal in a genuine relative limit level imply the
finite closure, Separation and functional Replacement needed for forcing. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  (H : LevelObservation level) (B : ZFSet.{u}) {θ : Ordinal.{u}}
  (hθ : Order.IsSuccLimit θ)
  {i : Ordinal.{u}} {x y : ZFSet.{u}}

/-- Absolute comparison with an unordered pair in any transitive level. -/
def unorderedTest {I : Type} (p a b : I) : language.Formula I :=
  let z : language.Term (I ⊕ Fin 1) := .var (.inr 0)
  ((Relations.formula₂ Rel.mem z (.var (.inl p))).iff
    (z.equal (.var (.inl a)) ⊔ z.equal (.var (.inl b)))).iAlls (Fin 1)

theorem realize_unorderedTest {X : ZFSet.{u}} (tr : X.IsTransitive)
    {I : Type} (v : I → ↥X) (p a b : I) :
    letI := structureOn B X
    (unorderedTest p a b).Realize v ↔ (v p).val = ({(v a).val, (v b).val} : ZFSet) := by
  let := structureOn B X
  simp only [unorderedTest, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_rel₂, Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Subtype.ext_iff]
  change (∀ w : Fin 1 → ↥X, (w 0).val ∈ (v p).val ↔
    (w 0).val = (v a).val ∨ (w 0).val = (v b).val) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      exact (h (fun _ => ⟨z, tr.mem_trans hz (v p).prop⟩)).mp hz
    · rintro (rfl | rfl)
      · exact (h (fun _ => v a)).mpr (.inl rfl)
      · exact (h (fun _ => v b)).mpr (.inr rfl)
  · intro h w
    rw [h, ZFSet.mem_pair]

/-- Besides the two coordinates, quantify over the two members of the
Kuratowski pair. All four witnesses occur in the transitive carrier. -/
def productTest : language.Formula (Fin 3) :=
  let m (a b : Fin 7) := Relations.formula₂ (L := language) Rel.mem (.var a) (.var b)
  existsRest (m := 3) (n := 4)
    (m 3 1 ⊓ (m 4 2 ⊓ (unorderedTest 5 3 3 ⊓
      (unorderedTest 6 3 4 ⊓ unorderedTest 0 5 6))))

theorem realize_productTest {X : ZFSet.{u}} (tr : X.IsTransitive) (z a b : X) :
    letI := structureOn B X
    productTest.Realize ![z,a,b] ↔ z.val ∈ ZFSet.prod a.val b.val := by
  let := structureOn B X
  simp only [productTest, realize_existsRest, Formula.realize_inf,
    Formula.realize_rel₂, realize_unorderedTest B tr]
  change (∃ w : Fin 4 → ↥X, (w 0).val ∈ a.val ∧ (w 1).val ∈ b.val ∧
    (w 2).val = ({(w 0).val,(w 0).val} : ZFSet) ∧
    (w 3).val = ({(w 0).val,(w 1).val} : ZFSet) ∧
    z.val = ({(w 2).val,(w 3).val} : ZFSet)) ↔ _
  simp only [ZFSet.pair_eq_singleton]
  constructor
  · rintro ⟨w,ha,hb,hu,hv,he⟩
    refine ZFSet.mem_prod.mpr ⟨_,ha,_,hb,?_⟩
    rw [he,hu,hv,ZFSet.pair]
  · intro h
    obtain ⟨u,hu,v,hv,e⟩ := ZFSet.mem_prod.mp h
    have hz := z.prop
    rw [e,ZFSet.pair] at hz
    exact ⟨![⟨u,tr.mem_trans hu a.prop⟩,⟨v,tr.mem_trans hv b.prop⟩,
      ⟨_,tr.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hz⟩,
      ⟨_,tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hz⟩],hu,hv,rfl,rfl,e⟩

include H in
theorem upair_stage (hx : x ∈ level B i) (hy : y ∈ level B i) :
    ({x,y} : ZFSet) ∈ level B (i+1) := by
  let := structureOn B (level B i)
  apply (H.succ B i _).mpr
  refine ⟨?_, 2, (Term.var 0).equal (.var 1) ⊔ (Term.var 0).equal (.var 2),
    ![⟨x,hx⟩,⟨y,hy⟩],fun z => ?_⟩
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl <;> assumption
  · rw [ZFSet.mem_pair, Formula.realize_sup, Formula.realize_equal, Formula.realize_equal]
    exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

include H in
theorem product_stage (hx : x ∈ level B i) (hy : y ∈ level B i) :
    ZFSet.prod x y ∈ level B (i+1+1+1) := by
  have tr := H.transitive B i
  have sub : level B i ⊆ level B (i+1+1) :=
    H.monotone B ((le_self_add).trans le_self_add)
  apply (H.succ B _ _).mpr
  refine ⟨?_, 2, productTest, ![⟨x,sub hx⟩,⟨y,sub hy⟩],fun z =>
    (realize_productTest B (H.transitive _ _) z ⟨x,sub hx⟩ ⟨y,sub hy⟩).symm⟩
  intro p hp
  obtain ⟨u,hu,v,hv,rfl⟩ := ZFSet.mem_prod.mp hp
  have h := tr.mem_trans hu hx
  have hs := upair_stage H B h h
  rw [ZFSet.pair_eq_singleton] at hs
  exact upair_stage H B hs (upair_stage H B h (tr.mem_trans hv hy))

include H hθ in
theorem two_births (hx : x ∈ level B θ) (hy : y ∈ level B θ) :
    ∃ a < θ, x ∈ level B a ∧ y ∈ level B a := by
  obtain ⟨a,ha,xa⟩ := (H.limit_iff B hθ _).mp hx
  obtain ⟨b,hb,yb⟩ := (H.limit_iff B hθ _).mp hy
  exact ⟨max a b, max_lt ha hb, H.monotone B (le_max_left _ _) xa,
    H.monotone B (le_max_right _ _) yb⟩

include H hθ in
theorem groundBase : GroundBase (level B θ) where
  upair := by
    intro x y hx hy
    obtain ⟨a,ha,u,v⟩ := two_births H B hθ hx hy
    exact H.monotone B (hθ.add_one_lt ha).le (upair_stage H B u v)
  sUnion := by
    intro x hx
    obtain ⟨a,ha,u⟩ := (H.limit_iff B hθ _).mp hx
    have tr := H.transitive B a
    let := structureOn B (level B a)
    apply H.monotone B (hθ.add_one_lt ha).le
    apply (H.succ B _ _).mpr
    refine ⟨?_, 1, existsSecond (Relations.formula₂ Rel.mem (.var 1) (.var 2) ⊓
      Relations.formula₂ Rel.mem (.var 0) (.var 1)),fun _ => ⟨x,u⟩,fun z => ?_⟩
    · intro z hz
      obtain ⟨t,ht,htz⟩ := ZFSet.mem_sUnion.mp hz
      exact tr.mem_trans htz (tr.mem_trans ht u)
    · rw [ZFSet.mem_sUnion,realize_existsSecond]
      simp only [Formula.realize_inf,Formula.realize_rel₂]
      exact ⟨fun ⟨t,ht,hz⟩ => ⟨⟨t,tr.mem_trans ht u⟩,ht,hz⟩,
        fun ⟨t,ht,hz⟩ => ⟨t.val,ht,hz⟩⟩
  prod := by
    intro x y hx hy
    obtain ⟨a,ha,u,v⟩ := two_births H B hθ hx hy
    exact H.monotone B (hθ.add_one_lt (hθ.add_one_lt (hθ.add_one_lt ha))).le
      (product_stage H B u v)

def groundArena (H : LevelObservation level) (B : ZFSet.{u}) {θ : Ordinal.{u}}
    (hθ : Order.IsSuccLimit θ) : Arena.{u} :=
  ⟨level B θ,B,H.transitive B θ,groundBase H B hθ⟩


variable (cuts : ∀ a < θ, ∃ c < θ, a < c ∧ Elementary B (level B c) B (level B θ))
  {m : ℕ}

include H hθ cuts in
theorem parameters_below (d : level B θ) (p : Fin m → ↥(level B θ)) :
    ∃ i < θ, d.val ∈ level B i ∧ (∀ j, (p j).val ∈ level B i) ∧
      Elementary B (level B i) B (level B θ) := by
  obtain ⟨a,ha,hd⟩ := (H.limit_iff B hθ _).mp d.prop
  choose b hb hp using fun j => (H.limit_iff B hθ _).mp (p j).prop
  have hs : Finset.univ.sup b < θ :=
    (Finset.sup_lt_iff (bot_le.trans_lt ha)).mpr fun j _ => hb j
  obtain ⟨i,hi,hi',he⟩ := cuts _ (max_lt ha hs)
  obtain ⟨ai,bi⟩ := max_lt_iff.mp hi'
  exact ⟨i,hi,H.monotone B ai.le hd,
    fun j => H.monotone B ((Finset.le_sup (Finset.mem_univ j)).trans bi.le) (hp j),he⟩

include H hθ in
/-- Only membership in the earlier cut is required for positive instances.
The output set itself can be in its successor. -/
theorem level_trace (hi : i < θ) (e : Elementary B (level B i) B (level B θ))
    (φ : language.Formula (Fin (m+1))) (v : Fin m → ↥(level B θ))
    (hv : ∀ j, (v j).val ∈ level B i) :
    letI := structureOn B (level B θ)
    (∀ y : level B θ, φ.Realize (Fin.cons y v) → y.val ∈ level B i) →
      ∃ s ∈ level B θ, ∀ y : level B θ, y.val ∈ s ↔ φ.Realize (Fin.cons y v) := by
  let := structureOn B (level B θ)
  let := structureOn B (level B i)
  intro hbound
  obtain ⟨sub,he⟩ := e
  let w : Fin m → ↥(level B i) := fun j => ⟨_,hv j⟩
  have eq : inclusion sub ∘ w = v := rfl
  obtain ⟨s,ss,hs⟩ := subset_by_formula B (level B i) φ w
  have hm := (H.succ B i s).mpr ⟨ss,m,φ,w,hs⟩
  refine ⟨s,H.monotone B (hθ.add_one_lt hi).le hm,fun y => ?_⟩
  have aux (hy : y.val ∈ level B i) : y.val ∈ s ↔ φ.Realize (Fin.cons y v) := by
    let z : level B i := ⟨_,hy⟩
    have t := he φ (Fin.cons z w)
    rw [Fin.comp_cons,eq] at t
    exact (hs z).trans t.symm
  exact ⟨fun h => (aux (ss h)).mp h,fun h => (aux (hbound y h)).mpr h⟩

theorem cons_in_level {X Y : ZFSet.{u}} {p : Fin m → ↥X}
    (hp : ∀ j, (p j).val ∈ Y) (z : X) (hz : z.val ∈ Y) :
    ∀ j : Fin (m+1), (Fin.cons (α := fun _ => ↥X) z p j).val ∈ Y := by
  intro j
  cases j using Fin.cases with
  | zero => exact hz
  | succ a => simpa using hp a

include H hθ cuts in
theorem level_separate {d : ZFSet.{u}} (hd : d ∈ level B θ)
    (φ : language.Formula (Fin (m+1))) (p : Fin m → ↥(level B θ))
    (R : ZFSet.{u} → Prop)
    (hr : ∀ z : level B θ, @Formula.Realize language _ (structureOn B (level B θ)) _
      φ (Fin.cons z p) ↔ R z.val) :
    DecisionFormula.Separate (level B θ) d R := by
  let := structureOn B (level B θ)
  let a : level B θ := ⟨d,hd⟩
  obtain ⟨i,hi,ha,hp,e⟩ := parameters_below H B hθ cuts a p
  have bound (z : level B θ)
      (hz : (Schemas.restricted φ).Realize (Fin.cons z (Fin.cons a p))) :
      z.val ∈ level B i := by
    rw [Schemas.realize_restricted] at hz
    exact (H.transitive B i).mem_trans hz.1 ha
  obtain ⟨s,hs,t⟩ := level_trace H B hθ hi e (Schemas.restricted φ) (Fin.cons a p)
    (cons_in_level hp a ha) bound
  refine ⟨s,hs,fun z hz => ?_⟩
  have h := t ⟨z,hz⟩
  rw [Schemas.realize_restricted,hr] at h
  exact h

include H hθ cuts in
theorem level_replace (ψ : language.Formula (Fin (m+2))) (p : Fin m → ↥(level B θ))
    (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hr : ∀ x y : level B θ, @Formula.Realize language _ (structureOn B (level B θ)) _
      ψ (Fin.cons y (Fin.cons x p)) ↔ R x.val y.val) :
    CheckFormula.Replace (level B θ) R := by
  let := structureOn B (level B θ)
  intro d hd total
  let a : level B θ := ⟨d,hd⟩
  obtain ⟨i,hi,ha,hp,e⟩ := parameters_below H B hθ cuts a p
  have bound (y : level B θ)
      (hy : (Schemas.imageTest ψ).Realize (Fin.cons y (Fin.cons a p))) :
      y.val ∈ level B i := by
    rw [Schemas.realize_imageTest] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    obtain ⟨z,hz,h⟩ := Schemas.witness e ψ (Fin.cons x p)
      (cons_in_level hp x ((H.transitive B i).mem_trans hx ha)) ⟨y,hxy⟩
    obtain ⟨_,_,_,uniq⟩ := total x.val hx
    rwa [(uniq y.val y.prop ((hr x y).mp hxy)).trans
      (uniq z.val z.prop ((hr x z).mp h)).symm]
  obtain ⟨s,hs,t⟩ := level_trace H B hθ hi e (Schemas.imageTest ψ) (Fin.cons a p)
    (cons_in_level hp a ha) bound
  refine ⟨s,hs,fun z hz => ?_⟩
  have h := t ⟨z,hz⟩
  rw [Schemas.realize_imageTest] at h
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨x.val,hx,(hr x _).mp hxy⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨⟨x,(H.transitive B θ).mem_trans hx hd⟩,hx,(hr _ ⟨z,hz⟩).mpr hxy⟩

include cuts in
/-- Reindex the finite parameters for Def, keeping both the input and output
slots of Replacement separate from every ordinary parameter. -/
theorem groundSchemes : Schemes (groundArena H B hθ) := by
  let := structureOn B (level B θ)
  let W := groundArena H B hθ
  constructor
  · intro I fi R dp v d hd
    obtain ⟨φ,hφ⟩ := dp
    let := Fintype.ofFinite I
    let e := Fintype.equivFin I
    let p : Fin (Fintype.card I) → ↥(level B θ) := v ∘ e.symm
    let ρ : I ⊕ Fin 1 → Fin (Fintype.card I + 1) :=
      Sum.elim (fun j => (e j).succ) (fun _ => 0)
    refine level_separate H B hθ cuts hd (φ.relabel ρ) p (R W v) ?_
    intro z
    rw [Formula.realize_relabel]
    have eq : Fin.cons (α := fun _ => ↥(level B θ)) z p ∘ ρ =
        Sum.elim v (fun _ : Fin 1 => z) := by
      funext j
      cases j with
      | inl j =>
        simp only [ρ,Function.comp_apply,Sum.elim_inl,Fin.cons_succ]
        exact congrArg v (e.symm_apply_apply j)
      | inr j => rfl
    rw [eq]
    exact hφ W (Sum.elim v fun _ => z)
  · intro I fi R dp v
    obtain ⟨ψ,hψ⟩ := dp
    let := Fintype.ofFinite I
    let e := Fintype.equivFin I
    let p : Fin (Fintype.card I) → ↥(level B θ) := v ∘ e.symm
    let ρ : I ⊕ Fin 2 → Fin (Fintype.card I + 2) :=
      Sum.elim (fun j => (e j).succ.succ) ![1,0]
    refine level_replace H B hθ cuts (ψ.relabel ρ) p (R W v) ?_
    intro x y
    rw [Formula.realize_relabel]
    have eq : Fin.cons (α := fun _ => ↥(level B θ)) y (Fin.cons x p) ∘ ρ =
        Sum.elim v ![x,y] := by
      funext j
      cases j with
      | inl j =>
        simp only [ρ,Function.comp_apply,Sum.elim_inl,Fin.cons_succ]
        exact congrArg v (e.symm_apply_apply j)
      | inr j => cases j using Fin.cases with
        | zero => rfl
        | succ k => rw [Fin.eq_zero k]; rfl
    rw [eq]
    exact hψ W (Sum.elim v ![x,y])

end IU.CardinalFoundation.Survival
