import IUActualSurvivalAmbient
import IUActualSurvivalDiagram

/-! Recognition of the full set of true finite diagram entries in an
ambient transitive universe. Each genuine entry belongs to the universe
by closure under coding finite syntax and environments. -/

noncomputable section
namespace IU.CardinalFoundation.Survival.Ambient
open Relative Mark IndiscernibleTerms Inside
open Relative.Internal (mem_ω)
universe u

variable {I : Type} {m : ℕ} {P D R E z : Fn.{u} I}

namespace World
variable (W : World.{u}) {d : ZFSet.{u}}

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

theorem diagram_subset (P D R E : W.X) :
    Silver.DiagramSet P.val D.val R.val E.val ⊆ W.X := by
  intro z hz
  obtain ⟨_,n,φ,v,rfl,_⟩ := ZFSet.mem_sep.mp hz
  exact W.pair (W.pair (W.num n) (W.num 0))
    (W.pair (W.code_mem φ) (W.env_mem E.prop v default))

theorem diagram_iff (P D R E s : W.X) :
    (∀ z : W.X, z.val ∈ s.val ↔ W.inDiagram P.val D.val R.val E.val z.val) ↔
      s.val = Silver.DiagramSet P.val D.val R.val E.val := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (W.inDiagram_iff P D R E z).mp ((h ⟨_,W.tr.mem_trans hz s.prop⟩).mp hz)
    · intro hz
      exact (h ⟨_,W.diagram_subset P D R E hz⟩).mpr ((W.inDiagram_iff P D R E z).mpr hz)
  · intro h z
    rw [h,W.inDiagram_iff P D R E]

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

/-- Test equality with the complete diagram, including the empty tuple. -/
theorem DP.diagram (P D R E s : I) :
    DP.{u} (I := I) (fun _ v =>
      (v s).val = Silver.DiagramSet (v P).val (v D).val (v R).val (v E).val) := by
  have x (j : I) := (DF.var.{u} j).up
  have q := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((q.mem (x s)).iff (DP.inDiagram (x P) (x D) (x R) (x E) q)).all.congr
    (fun W v => W.diagram_iff (v P) (v D) (v R) (v E) (v s))

end IU.CardinalFoundation.Survival.Ambient
