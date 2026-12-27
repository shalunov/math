import IUActualSurvivalTables
import IUActualSharpSet

/-! The actual set of true diagram codes is available in an arbitrary
survival world. One elementary cut bounds all finite codes, without
requiring a power set of the ambient domain inside the world. -/

noncomputable section
namespace IU.CardinalFoundation.Survival.Inner
open FirstOrder FirstOrder.Language Relative Mark IndiscernibleTerms Inside
open Relative.Internal (mem_ω)
open Relative.Internal.World (env_free env_empty unsnoc)
open scoped Ordinal
universe u
attribute [local instance] structureOnX

variable {I : Type} {m k : ℕ} {P D R E z : Fn.{u} I}

/-- Each finite piece of syntax is a parameter-free definable object. -/
theorem DF.operandConst (t : language.Term (Fin m ⊕ Fin k)) :
    DF.{u} (I := I) (fun _ _ => operand t) := by
  cases t with
  | func r => exact Empty.elim r
  | var i => cases i <;> exact (DF.num _).pair (DF.num _)

theorem DF.syntaxConst (φ : language.BoundedFormula (Fin m) k) :
    DF.{u} (I := I) (fun _ _ => syntaxCode φ) := by
  induction φ with
  | falsum => exact (DF.num _).node (DF.num _) (DF.num _)
  | equal a b => exact (DF.num _).node (DF.operandConst a) (DF.operandConst b)
  | rel r t =>
    cases r
    · exact (DF.num _).node (DF.operandConst (t 0)) (DF.operandConst (t 1))
    · exact (DF.num _).node (DF.operandConst (t 0)) (DF.operandConst (t 0))
  | imp _ _ ih jh => exact (DF.num _).node ih jh
  | all _ ih => exact (DF.num _).node ((DF.num _).pair (DF.num _)) ih

namespace World
variable (W : World.{u}) {Y d : ZFSet.{u}}

/-- Reflect the output, not the definability hypothesis, to the cut. -/
theorem elementary_value [Finite I] {f : Fn.{u} I} (df : DF f)
    (he : Elementary W.A Y W.A W.X) (v : I → ↥Y) :
    f W (inclusion he.choose ∘ v) ∈ Y := by
  obtain ⟨φ,spec⟩ := df.2
  let a := inclusion he.choose ∘ v
  let x : W.X := ⟨f W a,df.1 W a⟩
  have eq (y : W.X) : φ.Realize (Sum.elim a (fun _ => y)) ↔ y.val = f W a :=
    spec W _
  obtain ⟨y,hy⟩ := witnesses_of_elementary he.choose he φ v x ((eq x).mpr rfl)
  exact (eq _).mp hy ▸ y.prop

theorem elementary_env (he : Elementary W.A Y W.A W.X)
    (tr : Y.IsTransitive) (hd : d ∈ Y) (v : Fin m → ↥d) :
    env v (default : Fin 0 → ↥d) ∈ Y := by
  induction m with
  | zero =>
    rw [env_empty]
    exact W.elementary_value DF.zero he (I := Fin 0) Fin.elim0
  | succ m ih =>
    obtain ⟨u,x,rfl⟩ := unsnoc v
    rw [env_free]
    have a := DF.var.{u} (I := Fin 2) 0
    have b := DF.var.{u} (I := Fin 2) 1
    exact W.elementary_value ((((DF.num 0).pair (DF.num m)).pair a).ins b)
      he ![⟨x.val,tr.mem_trans x.prop hd⟩,⟨_,ih u⟩]

theorem elementary_code (he : Elementary W.A Y W.A W.X)
    (tr : Y.IsTransitive) (hd : d ∈ Y)
    (φ : language.Formula (Fin m)) (v : Fin m → ↥d) :
    Silver.Code φ v ∈ Y :=
  W.elementary_value ((DF.num m).key (DF.num 0) (DF.syntaxConst φ) (DF.var (I := Fin 1) 0))
    he ![⟨_,W.elementary_env he tr hd v⟩]

/-- On the free-variable environment the entries allowed by the query
are precisely the fixed block and the chosen representatives. -/
theorem env_fits (D R : ZFSet.{u}) (hd : d ∈ W.X) (v : Fin m → ↥d) :
    Silver.Allowed W.X D R (env v (default : Fin 0 → ↥d)) ↔ Silver.Fits D R v := by
  constructor
  · intro h j
    exact h ⟨freeKey j.val,W.pair (W.num _) (W.num _)⟩
      ⟨_,W.tr.mem_trans (v j).prop hd⟩ ((env_read v default (.inl j) _).mpr rfl)
  · intro h i y hy
    obtain ⟨j,_,e⟩ := pair_mem_graph.mp hy
    rw [← e]
    cases j with
    | inl j => exact h j
    | inr j => exact j.elim0

def inDiagram (P D R E z : ZFSet.{u}) : Prop :=
  ∃ t : Fin 3 → ↥W.X, W.holdsFor P E (t 0).val (numeral 0) (t 1).val (t 2).val ∧
    Silver.Allowed W.X D R (t 2).val ∧
    z = key (t 0).val (numeral 0) (t 1).val (t 2).val

theorem inDiagram_iff (P D R E : W.X) (z : ZFSet.{u}) :
    W.inDiagram P.val D.val R.val E.val z ↔
      z ∈ Silver.DiagramSet P.val D.val R.val E.val := by
  constructor
  · rintro ⟨t,h,allowed,e⟩
    obtain ⟨n,hn⟩ := mem_ω.mp h.1
    rw [hn] at h e
    obtain ⟨φ,v,w,hφ,he,r⟩ := (W.holdsFor_iff P E.prop (t 2).prop).mp h
    rw [Unique.eq_default w] at he r
    rw [he] at allowed
    rw [e,← hφ,he]
    exact ZFSet.mem_sep.mpr ⟨row_bound φ v default,n,φ,v,rfl,
      (W.env_fits D.val R.val E.prop v).mp allowed,r⟩
  · intro hz
    obtain ⟨_,n,φ,v,rfl,hv,h⟩ := ZFSet.mem_sep.mp hz
    exact ⟨![⟨_,W.num n⟩,⟨_,W.code_mem φ⟩,⟨_,W.env_mem E.prop v default⟩],
      (W.holdsFor_row P E.prop φ v default).mpr h,
      (W.env_fits D.val R.val E.prop v).mpr hv,rfl⟩

end World

theorem DP.inDiagram (hp : DF P) (hd : DF D) (hr : DF R) (he : DF E) (hz : DF z) :
    DP (I := I) (fun W v => W.inDiagram (P W v) (D W v) (R W v) (E W v) (z W v)) := by
  let ρ : I → I ⊕ Fin 3 := Sum.inl
  have t (i : Fin 3) := DF.var.{u} (I := I ⊕ Fin 3) (.inr i)
  have i := DF.var.{u} (I := (I ⊕ Fin 3) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 3) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have allowed := (((i.up.pair y).mem (t 2).up.up).imp
    ((y.mem (hd.re ρ).up.up).or (y.mem (hr.re ρ).up.up))).all.all
  have eq := (hz.re ρ).eq ((t 0).key (DF.num 0) (t 1) (t 2))
  exact ((DP.holdsFor (he.re ρ) (t 0) (DF.num 0) (t 1) (t 2) (hp.re ρ)).and
    (allowed.and eq)).exs

def diagramFormula : language.Formula (Fin 5) :=
  (DP.inDiagram (DF.var.{u} (I := Fin 5) 1) (DF.var 2) (DF.var 3) (DF.var 4) (DF.var 0)).choose

namespace World
variable (W : World.{u})

theorem diagramFormula_iff (z P D R E : W.X) :
    diagramFormula.{u}.Realize ![z,P,D,R,E] ↔
      z.val ∈ Silver.DiagramSet P.val D.val R.val E.val :=
  ((DP.inDiagram (DF.var.{u} (I := Fin 5) 1) (DF.var 2) (DF.var 3) (DF.var 4) (DF.var 0)).choose_spec
    W ![z,P,D,R,E]).trans (W.inDiagram_iff P D R E z.val)

/-- This is the literal set of diagram codes, on every domain in the
same universe, including empty domains and nullary formulas. -/
theorem diagram_mem (P D R E : W.X) :
    Silver.DiagramSet P.val D.val R.val E.val ∈ W.X := by
  obtain ⟨Y,hY,tr,hE,_,el⟩ := W.cover E.prop W.omega_mem
  obtain ⟨s,hs⟩ := W.separation ⟨Y,hY⟩ ![P,D,R,E] diagramFormula.{u}
  suffices e : s.val = Silver.DiagramSet P.val D.val R.val E.val by
    exact e ▸ s.prop
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    let a : W.X := ⟨_,W.tr.mem_trans h s.prop⟩
    exact (W.diagramFormula_iff a P D R E).mp ((hs a).mp h).2
  · intro h
    have hzy : z ∈ Y := by
      obtain ⟨_,n,φ,v,rfl,_⟩ := ZFSet.mem_sep.mp h
      exact W.elementary_code el tr hE φ v
    let a : W.X := ⟨_,W.tr.mem_trans hzy hY⟩
    exact (hs a).mpr ⟨hzy,(W.diagramFormula_iff a P D R E).mpr h⟩

end World
end IU.CardinalFoundation.Survival.Inner
