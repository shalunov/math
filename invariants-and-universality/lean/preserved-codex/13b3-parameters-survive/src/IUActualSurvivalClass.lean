import IUActualSurvivalHistory
import IUActualRelativePredicateClass

/-!
# Relative class membership in a transitive extension and its elementary cut

The upper ordinal height θ and the lower height i are read from their
actual ordinals. Neither domain is assumed to be a relative level.
Only one bounded history is needed per ordinal. The smaller structure
receives each actual value by elementarity, without any schemes there.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Inner
open FirstOrder FirstOrder.Language Relative Mark
open Relative.Internal (map_one map_two map_three)
universe u
attribute [local instance] structureOnX

/-- At [z,a,P], quantify the Kuratowski pair (a,z) and ask whether it is
the terminal pair of a bounded history for P through a. -/
def stageValueFor : language.Formula (Fin 3) :=
  let pair := (DF.var.{u} (I := Fin 3) 1).pair (DF.var 0)
  let args : Fin 3 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 2]
  (pair.2.choose ⊓ terminalFor.{u}.relabel args).iExs (Fin 1)

/-- At [y,a,P], ask for the stage value z and require y ∈ z. -/
def stageMemberFor : language.Formula (Fin 3) :=
  let args : Fin 3 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 2]
  let mem : language.Formula (Fin 3 ⊕ Fin 1) :=
    Relations.formula₂ Rel.mem (.var (.inl 0)) (.var (.inr 0))
  (stageValueFor.{u}.relabel args ⊓ mem).iExs (Fin 1)

/-- At [y,P], the terminal test also guards the quantified ordinal. -/
def classFor : language.Formula (Fin 2) :=
  existsSecond (n := 1) stageMemberFor.{u}

theorem realize_classFor {M : Type*} [language.Structure M] (y P : M) :
    classFor.{u}.Realize ![y,P] ↔ ∃ a : M, stageMemberFor.{u}.Realize ![y,a,P] :=
  realize_existsSecond (n := 1) stageMemberFor.{u} y ![P]

namespace World
variable (W : World.{u})

theorem stageValueFor_iff (z a P : W.X) :
    stageValueFor.{u}.Realize ![z,a,P] ↔
      ∃ b < W.θ, a.val = b.toZFSet ∧ z.val = W.level P.val b := by
  have pair := (DF.var.{u} (I := Fin 3) 1).pair (DF.var 0)
  have test : stageValueFor.{u}.Realize ![z,a,P] ↔
      ∃ p : W.X, p.val = ZFSet.pair a.val z.val ∧ terminalFor.{u}.Realize ![p,a,P] := by
    rw [stageValueFor,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,pair.2.choose_spec]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨p,h⟩ => ⟨fun _ => p,h⟩⟩
  rw [test]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨b,hb,ha,e⟩ := (W.terminalFor_iff P p a).mp t
    exact ⟨b,hb,ha,(ZFSet.pair_inj.mp (hp.symm.trans e)).2⟩
  · rintro ⟨b,hb,ha,hz⟩
    let p : W.X := ⟨_,W.pair a.property z.property⟩
    exact ⟨p,rfl,(W.terminalFor_iff P p a).mpr ⟨b,hb,ha,ZFSet.pair_inj.mpr ⟨ha,hz⟩⟩⟩

theorem stageMemberFor_iff (y a P : W.X) :
    stageMemberFor.{u}.Realize ![y,a,P] ↔
      ∃ b < W.θ, a.val = b.toZFSet ∧ y.val ∈ W.level P.val b := by
  have test : stageMemberFor.{u}.Realize ![y,a,P] ↔
      ∃ z : W.X, stageValueFor.{u}.Realize ![z,a,P] ∧ y.val ∈ z.val := by
    rw [stageMemberFor,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,Formula.realize_rel₂]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩
  rw [test]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨b,hb,e,r⟩ := (W.stageValueFor_iff z a P).mp hz
    exact ⟨b,hb,e,r ▸ hy⟩
  · rintro ⟨b,hb,e,hy⟩
    let z : W.X := ⟨_,(W.boundedFor P hb).2.1⟩
    exact ⟨z,(W.stageValueFor_iff z a P).mpr ⟨b,hb,e,rfl⟩,hy⟩

theorem classFor_iff (y P : W.X) :
    classFor.{u}.Realize ![y,P] ↔ y.val ∈ W.level P.val W.θ := by
  rw [realize_classFor,W.H.limit_iff P.val W.lim]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨b,hb,_,hy⟩ := (W.stageMemberFor_iff y a P).mp t
    exact ⟨b,hb,hy⟩
  · rintro ⟨b,hb,hy⟩
    exact ⟨⟨_,W.index_mem hb⟩,(W.stageMemberFor_iff _ _ _).mpr ⟨b,hb,rfl,hy⟩⟩

theorem classFor_subset (P : W.X) : W.level P.val W.θ ⊆ W.X := by
  intro y hy
  obtain ⟨b,hb,h⟩ :=
    (W.H.limit_iff P.val W.lim y).mp hy
  exact W.tr.mem_trans h (W.boundedFor P hb).2.1

variable {i : Ordinal.{u}} {C Y : ZFSet.{u}}

/-- All actual lower ordinals occur in the larger structure. -/
theorem cut_le (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (e : Elementary C Y W.A W.X) : i ≤ W.θ := by
  by_contra! lt
  exact (lt_irrefl _) ((W.ord W.θ).mp (e.choose ((ord _).mpr lt)))

/-- Reflect zero and the successor of every lower ordinal. -/
theorem cut_isSuccLimit (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (tr : Y.IsTransitive) (e : Elementary C Y W.A W.X) : Order.IsSuccLimit i := by
  let := structureOn C Y
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · let z : W.X := ⟨_,W.empty⟩
    have t := e.choose_spec (Schemas.hasOutput (m := 0) zeroFormula) ![]
    rw [Schemas.realize_hasOutput,Schemas.realize_hasOutput] at t
    obtain ⟨w,hw⟩ := t.mp ⟨z,(realize_zeroFormula W.A W.X W.tr z).mpr rfl⟩
    have hz : (∅ : ZFSet.{u}) ∈ Y := (realize_zeroFormula C Y tr w).mp hw ▸ w.property
    have hi : (0 : Ordinal.{u}) < i := (ord _).mp (by rwa [Ordinal.toZFSet_zero])
    exact hi.ne'
  · intro b hb
    let x : Y := ⟨_,(ord _).mpr hb⟩
    let u := inclusion e.choose x
    have h := e.choose_spec (existsSecond (n := 0) succFormula) ![x]
    rw [map_one] at h
    have step : (∃ t : W.X, succFormula.Realize ![u,t]) ↔ ∃ t : Y, succFormula.Realize ![x,t] :=
      (realize_existsSecond (n := 0) succFormula u ![]).symm.trans
        (h.trans (realize_existsSecond (n := 0) succFormula x ![]))
    let s : W.X := ⟨_,W.ins u.property u.property⟩
    obtain ⟨t,ht⟩ := step.mp ⟨s,(realize_succFormula W.A W.X W.tr u s).mpr rfl⟩
    have eq : t.val = insert b.toZFSet b.toZFSet := (realize_succFormula C Y tr x t).mp ht
    have ht' := t.property
    rw [eq,← Ordinal.toZFSet_add_one] at ht'
    exact (ord _).mp ht'

/-- Compare the fixed value formula by elementarity. The bound on b
comes from membership of the actual input ordinal in the lower stage. -/
theorem lower_stageValueFor (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (e : Elementary C Y W.A W.X) (z a P : Y) :
    @Formula.Realize language _ (structureOn C Y) _ stageValueFor.{u} ![z,a,P] ↔
      ∃ b < i, a.val = b.toZFSet ∧ z.val = W.level P.val b := by
  rw [← e.choose_spec stageValueFor.{u} ![z,a,P],map_three,W.stageValueFor_iff]
  constructor
  · rintro ⟨b,_,hb,hz⟩
    have h : b.toZFSet ∈ Y := (show a.val = b.toZFSet from hb) ▸ a.property
    exact ⟨b,(ord _).mp h,hb,hz⟩
  · rintro ⟨b,hb,ha,hz⟩
    exact ⟨b,hb.trans_le (W.cut_le ord e),ha,hz⟩

theorem lower_stageMemberFor (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (e : Elementary C Y W.A W.X) (y a P : Y) :
    @Formula.Realize language _ (structureOn C Y) _ stageMemberFor.{u} ![y,a,P] ↔
      ∃ b < i, a.val = b.toZFSet ∧ y.val ∈ W.level P.val b := by
  rw [← e.choose_spec stageMemberFor.{u} ![y,a,P],map_three,W.stageMemberFor_iff]
  constructor
  · rintro ⟨b,_,hb,hy⟩
    have h : b.toZFSet ∈ Y := (show a.val = b.toZFSet from hb) ▸ a.property
    exact ⟨b,(ord _).mp h,hb,hy⟩
  · rintro ⟨b,hb,ha,hy⟩
    exact ⟨b,hb.trans_le (W.cut_le ord e),ha,hy⟩

/-- Reflect a single actual value at every index below the cut. No
bounded history theorem is assumed for the lower structure. -/
theorem lower_value_mem (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (e : Elementary C Y W.A W.X)
    (P : Y) {b : Ordinal.{u}} (hb : b < i) : W.level P.val b ∈ Y := by
  let := structureOn C Y
  let a : Y := ⟨_,(ord _).mpr hb⟩
  let j := inclusion e.choose
  have h := e.choose_spec (Schemas.hasOutput (m := 2) stageValueFor.{u}) ![a,P]
  rw [map_two,Schemas.realize_hasOutput,Schemas.realize_hasOutput] at h
  let z : W.X := ⟨_,(W.boundedFor (j P) (hb.trans_le (W.cut_le ord e))).2.1⟩
  have hz := (W.stageValueFor_iff z (j a) (j P)).mpr ⟨b,hb.trans_le (W.cut_le ord e),rfl,rfl⟩
  obtain ⟨w,hw⟩ := h.mp ⟨z,hz⟩
  obtain ⟨c,_,ha,eq⟩ := (W.lower_stageValueFor ord e w a P).mp hw
  have bc : b = c := Ordinal.toZFSet_injective ha
  rw [bc,← eq]
  exact w.property

/-- Eliminate the quantified index in the lower domain itself. -/
theorem lower_classFor (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (tr : Y.IsTransitive) (e : Elementary C Y W.A W.X) (y P : Y) :
    @Formula.Realize language _ (structureOn C Y) _ classFor.{u} ![y,P] ↔
      y.val ∈ W.level P.val i := by
  let := structureOn C Y
  rw [realize_classFor,W.H.limit_iff P.val (W.cut_isSuccLimit ord tr e)]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨b,hb,_,hy⟩ := (W.lower_stageMemberFor ord e y a P).mp t
    exact ⟨b,hb,hy⟩
  · rintro ⟨b,hb,hy⟩
    let a : Y := ⟨_,(ord _).mpr hb⟩
    exact ⟨a,(W.lower_stageMemberFor ord e y a P).mpr ⟨b,hb,rfl,hy⟩⟩

theorem lower_classFor_subset (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (tr : Y.IsTransitive) (e : Elementary C Y W.A W.X) (P : Y) :
    W.level P.val i ⊆ Y := by
  intro y hy
  obtain ⟨b,hb,h⟩ := (W.H.limit_iff P.val (W.cut_isSuccLimit ord tr e) y).mp hy
  exact tr.mem_trans h (W.lower_value_mem ord e P hb)

/-- On parameters from the cut the two actual relative levels agree about
membership. The proof transfers just the fixed binary class test. -/
theorem lower_classFor_trace (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (tr : Y.IsTransitive) (e : Elementary C Y W.A W.X)
    (y P : Y) : y.val ∈ W.level P.val W.θ ↔ y.val ∈ W.level P.val i := by
  have h := e.choose_spec classFor.{u} ![y,P]
  rw [map_two,W.classFor_iff,W.lower_classFor ord tr e] at h
  exact h

end World
end Inner
end IU.CardinalFoundation.Survival
