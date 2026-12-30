import IU13BEmbRelative
import IU13BEmbOrdinals
import IU13BEmbPairs

/-! Neeman 2.8–2.10. All sets, including the two carriers and the level
histories, are elements of the same membership interpretation. The upper
cut is evaluated with quantifiers over that carrier, never over all sets. -/
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.Neeman

variable {M : ZFCModel.{0}} {X P α ρ F σ a b c x y A B C : M.obj}

/-- One rank history, including the indicated endpoint. -/
structure History (M : ZFCModel.{0}) (X α F : M.obj) : Prop where
  trans : M.isTrans X
  ord : M.Ordinal α
  height : M.mem α X
  book : M.mem F X
  level : RelativeLevels M X (M.succ α) F

/-- A genuine internal level. No ambient powerset absoluteness is required. -/
def CutAt (M : ZFCModel.{0}) (X α A : M.obj) :=
  ∃ F, History M X α F ∧ M.atPair F α A

namespace History
variable (h : History M X α F)
include h

theorem exists_at (lt : M.mem a (M.succ α)) : ∃ A, M.atPair F a A := (h.level _ lt).1

theorem read (lt : M.mem a (M.succ α)) (ha : M.atPair F a A) (hx : M.mem x X) :
    M.mem x A ↔ ∃ b, M.mem b a ∧ ∃ B, M.atPair F b B ∧ M.sub x B :=
  (h.level _ lt).2 _ ha _ hx

theorem unique (lt : M.mem a (M.succ α)) (ha : M.atPair F a A) (hb : M.atPair F a B) :
    A = B := by
  have u := h.trans _ (edge_mem h.trans h.book ha)
  have v := h.trans _ (edge_mem h.trans h.book hb)
  exact M.laws.ext _ _ fun x =>
    ⟨fun p => (h.read lt hb (u _ p)).mpr ((h.read lt ha (u _ p)).mp p),
     fun p => (h.read lt ha (v _ p)).mpr ((h.read lt hb (v _ p)).mp p)⟩

theorem below (lt : M.mem a (M.succ α)) (ha : M.atPair F a A)
    (ba : M.mem b a) (hb : M.atPair F b B) : M.mem B A ∧ M.sub B A := by
  have y := edge_mem h.trans h.book hb
  refine ⟨(h.read lt ha y).mpr ⟨_,ba,_,hb,fun _ t => t⟩,?_⟩
  intro x hx
  have z := h.trans _ y _ hx
  obtain ⟨c,cb,t⟩ := (h.read (below_top (below_le h.ord lt ba)) hb z).mp hx
  exact (h.read lt ha z).mpr ⟨c,(ordinal_le h.ord lt).1 _ ba _ cb,t⟩

theorem transitive (lt : M.mem a (M.succ α)) (ha : M.atPair F a A) :
    M.isTrans A := by
  intro x hx y hy
  obtain ⟨b,ba,B,hb,sub⟩ := (h.read lt ha (h.trans _ (edge_mem h.trans h.book ha) _ hx)).mp hx
  exact (h.below lt ha ba hb).2 _ (sub _ hy)

theorem lower (lt : M.mem a α) : History M X a F := by
  refine ⟨h.trans,ord_mem h.ord lt,h.trans _ h.height _ lt,h.book,fun i hi => h.level i ?_⟩
  exact below_top (((M.mem_succ _ _).mp hi).elim (h.ord.1 _ lt i) (fun e => e.symm ▸ lt))

theorem shift (e : Elementary M X P σ) (tp : M.isTrans P) (sx : M.mem (M.succ α) X) :
    History M P (M.app σ α) (M.app σ F) := by
  have α' := (e.1.2 _ h.height).1
  have F' := (e.1.2 _ h.book).1
  have image : M.app σ (M.succ α) = M.succ (M.app σ α) := by
    have t := e.transfer3 (((member M 2 0).iff
      ((member M 2 1).or (equal M 2 1))).all 2) sx h.height h.height
    have p : ∀ i, M.mem i P → (M.mem i (M.app σ (M.succ α)) ↔
        M.mem i (M.app σ α) ∨ i = M.app σ α) := t.mp (fun i _ => M.mem_succ _ _)
    apply M.laws.ext
    intro i
    rw [M.mem_succ]
    refine ⟨fun m => (p _ (tp _ (e.1.2 _ sx).1 _ m)).mp m,fun m => (p _ ?_).mpr m⟩
    exact m.elim (tp _ α' _) (fun q => q.symm ▸ α')
  refine ⟨tp,e.map_ordinal tp h.height h.ord,α',F',?_⟩
  rw [← image]
  exact (formula_iff tp (e.1.2 _ sx).1 F').mp
    ((e.transfer3 (dFormulaLevels M) sx sx h.book).mp
      ((formula_iff h.trans sx h.book).mpr h.level))

end History
end IU13B1.Neeman
