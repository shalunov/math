import IUActualSurvivalDiagram

/-! The actual set of elements of a set structure singled out by formulas
with finite parameter lists from a specified set. -/

noncomputable section
namespace IU.CardinalFoundation.Survival.Inner
open FirstOrder FirstOrder.Language Relative Mark IndiscernibleTerms Inside
open Relative.Internal (mem_ω next_num tailAddr tail_inj tuple)
open Relative.Internal.World (cons_env)
open scoped Ordinal
universe u
attribute [local instance] structureOnX

def Singly (A E S x : ZFSet.{u}) : Prop :=
  ∃ (n : ℕ) (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥E),
    (∀ i, (v i).val ∈ S) ∧ ∀ y : E,
      @Formula.Realize language _ (structureOn A E) _ φ (Fin.cons y v) ↔ y.val = x

def definableHull (A E S : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (Singly A E S) E

namespace World
variable (W : World.{u})

/-- Only the tail is subject to the parameter restriction. The free head
ranges over every member of E when testing uniqueness. -/
def singles (A E S x : ZFSet.{u}) : Prop :=
  ∃ n c p : W.X, n.val ∈ (ω : Ordinal).toZFSet ∧
    W.accepted (insert n.val n.val) (numeral 0) c.val ∧
    W.isTuple tailAddr E n.val p.val ∧
    (∀ i z : W.X, ZFSet.pair i.val z.val ∈ p.val → z.val ∈ S) ∧
    ∀ y : W.X, y.val ∈ E →
      (W.holdsFor A E (insert n.val n.val) (numeral 0) c.val
        (insert (ZFSet.pair (freeKey 0) y.val) p.val) ↔ y.val = x)

theorem tail_allowed (E : W.X) (S : ZFSet.{u}) {n : ℕ} (q : Fin n → ↥E.val) :
    (∀ i z : W.X, ZFSet.pair i.val z.val ∈ tuple tailAddr q → z.val ∈ S) ↔
      ∀ i, (q i).val ∈ S := by
  constructor
  · intro h i
    have ht := W.tuple_mem E.prop tailAddr (fun j =>
      W.pair (W.num 0) (W.ins (W.num j) (W.num j))) q
    have e : ZFSet.pair (tailAddr (numeral i.val)) (q i).val ∈ tuple tailAddr q :=
      mem_graph.mpr ⟨i,rfl⟩
    obtain ⟨a,b⟩ := W.coords (W.tr.mem_trans e ht)
    exact h ⟨_,a⟩ ⟨_,b⟩ e
  · intro h i z hz
    obtain ⟨j,_,e⟩ := pair_mem_graph.mp hz
    rw [← e]
    exact h j

theorem singles_iff (A E : W.X) (S x : ZFSet.{u}) :
    W.singles A.val E.val S x ↔ Singly A.val E.val S x := by
  have test {n : ℕ} (φ : language.Formula (Fin (n+1))) (q : Fin n → ↥E.val) (y : E.val) :
      W.holdsFor A.val E.val (insert (numeral n) (numeral n)) (numeral 0) (syntaxCode φ)
          (insert (ZFSet.pair (freeKey 0) y.val) (tuple tailAddr q)) ↔
        @Formula.Realize language _ (structureOn A.val E.val) _ φ (Fin.cons y q) := by
    rw [← cons_env,← next_num]
    exact W.holdsFor_row A E.prop φ (Fin.cons y q) Fin.elim0
  constructor
  · rintro ⟨n,c,p,hn,hc,hp,hs,h⟩
    obtain ⟨a,ha⟩ := mem_ω.mp hn
    rw [ha,← next_num] at hc
    rw [ha] at hp h
    obtain ⟨φ,hφ,_⟩ := W.accepted_iff.mp hc
    obtain ⟨q,hq⟩ := (W.tuple_iff E.prop p.prop tail_inj).mp hp
    rw [hq] at hs
    rw [← hφ,hq] at h
    refine ⟨a,φ,q,(W.tail_allowed E S q).mp hs,fun y => ?_⟩
    exact (test φ q y).symm.trans (h ⟨_,W.tr.mem_trans y.prop E.prop⟩ y.prop)
  · rintro ⟨n,φ,q,hs,h⟩
    have hp := W.tuple_mem E.prop tailAddr (fun i =>
      W.pair (W.num 0) (W.ins (W.num i) (W.num i))) q
    refine ⟨⟨_,W.num n⟩,⟨_,W.code_mem φ⟩,⟨_,hp⟩,numeral_mem_omega n,?_,
      (W.tuple_iff E.prop hp tail_inj).mpr ⟨q,rfl⟩,(W.tail_allowed E S q).mpr hs,?_⟩
    · have e := W.parse_complete φ
      rw [next_num] at e
      exact e
    · intro y hy
      exact (test φ q ⟨_,hy⟩).trans (h ⟨_,hy⟩)

end World

theorem DP.singles {I : Type} {A E S x : Fn.{u} I}
    (ha : DF A) (he : DF E) (hs : DF S) (hx : DF x) :
    DP (I := I) (fun W v => W.singles (A W v) (E W v) (S W v) (x W v)) := by
  have n := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have c := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have p := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have d := he.up.up.up
  have a := DP.accepted (n.ins n) (DF.num 0) c
  have b := DP.tuple tailAddr (fun i => (DF.num 0).pair (i.ins i)) d n p
  have g := (((y.up.pair z).mem p.up.up).imp (z.mem hs.up.up.up.up.up)).all.all
  have e := (((DF.num 0).pair (DF.num 0)).pair y).ins p.up
  have t := DP.holdsFor d.up (n.ins n).up (DF.num 0) c.up e ha.up.up.up.up
  have h := ((y.mem d.up).imp (t.iff (y.eq hx.up.up.up.up))).all
  exact ((n.mem DF.omega).and (a.and (b.and (g.and h)))).ex.ex.ex

theorem World.definableHull_mem (W : World.{u}) {A E S : ZFSet.{u}}
    (hA : A ∈ W.X) (hE : E ∈ W.X) (hS : S ∈ W.X) : definableHull A E S ∈ W.X := by
  obtain ⟨φ,test⟩ := DP.singles (DF.var.{u} (I := Fin 4) 1) (DF.var 2) (DF.var 3) (DF.var 0)
  let p : Fin 3 → ↥W.X := ![⟨A,hA⟩,⟨E,hE⟩,⟨S,hS⟩]
  obtain ⟨s,t⟩ := W.separation ⟨E,hE⟩ p φ
  have eq (x : W.X) : x.val ∈ s.val ↔ x.val ∈ E ∧ Singly A E S x.val :=
    (t x).trans (and_congr_right fun _ => (test W (Fin.cons x p)).trans
      (W.singles_iff ⟨A,hA⟩ ⟨E,hE⟩ S x.val))
  suffices e : s.val = definableHull A E S from e ▸ s.prop
  apply ZFSet.ext
  intro x
  rw [definableHull,ZFSet.mem_sep]
  exact ⟨fun h => (eq ⟨_,W.tr.mem_trans h s.prop⟩).mp h,
    fun h => (eq ⟨_,W.tr.mem_trans h.1 hE⟩).mpr h⟩

end IU.CardinalFoundation.Survival.Inner
