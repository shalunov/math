import IU13BMountFromStrength
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

/-- A well-founded order over the candidate, with an explicit bounded
strict initial segment for each point. -/
structure Narrow (M : ZFCModel.{0}) (P ρ V μ : M.obj) : Prop where
  wf : InternallyWellFounded M V μ
  dom : ∀ x z, M.atPair μ z x → M.mem z V
  linear : ∀ x y, M.mem x V → M.mem y V → x = y ∨ M.atPair μ x y ∨ M.atPair μ y x
  trans : ∀ x y z, M.atPair μ x y → M.atPair μ y z → M.atPair μ x z
  small : ∀ x, M.mem x V → ∃ W, M.mem W P ∧ Fits M P ρ W ∧
    ∀ z, M.atPair μ z x → M.mem z W

theorem Narrow.collapse (h : Narrow M P ρ V μ) :
    ∃ G B, BoundedRead M V μ G B ∧ M.InjOn G V ∧
      ∀ x, M.mem x V → M.isTrans (M.app G x) := by
  obtain ⟨B,G,c,_⟩ := actual_internal_collapse_total h.wf
  have m := c.2.1.map
  have read x (xv : M.mem x V) y :
      M.mem y (M.app G x) ↔ ∃ z, M.atPair μ z x ∧ M.app G z = y := by
    rw [c.2.2.2 _ _ (m.2 _ xv).2]
    exact ⟨fun ⟨z,_,q,e⟩ => ⟨z,q,map_at m e⟩,fun ⟨z,q,e⟩ =>
      ⟨z,h.dom _ _ q,q,e ▸ (m.2 _ (h.dom _ _ q)).2⟩⟩
  refine ⟨_,_,⟨h.wf,h.dom,fun _ xv => ⟨(m.2 _ xv).2,(m.2 _ xv).1⟩,
    fun _ _ t => map_at m t,read⟩,?_,?_⟩
  · intro x y a b e
    rcases h.linear _ _ a b with eq|lt|lt
    · exact eq
    · exact (not_self M _ ((read _ b _).mpr ⟨_,lt,e⟩)).elim
    exact (not_self M _ ((read _ a _).mpr ⟨_,lt,e.symm⟩)).elim
  intro x xv y yx z zy
  obtain ⟨t,u,rfl⟩ := (read _ xv _).mp yx
  obtain ⟨v,w,rfl⟩ := (read _ (h.dom _ _ u) _).mp zy
  exact (read _ xv _).mpr ⟨_,h.trans _ _ _ w u,rfl⟩

theorem initial_mem (o : M.Ordinal ρ) (t : M.isTrans A) (s : M.sub A ρ)
    (miss : ¬ M.sub ρ A) : M.mem A ρ := by
  obtain ⟨U,u⟩ := M.cut ρ (M.env A) (fun x => ¬ M.mem (x 0) (x 1)) (by sets16410)
  change ∀ x, M.mem x U ↔ M.mem x ρ ∧ ¬M.mem x A at u
  obtain ⟨x,h⟩ := not_forall.mp miss
  obtain ⟨i,iu,k⟩ := M.laws.foundation _ (nonempty_set ((u _).mpr (Classical.not_imp.mp h)))
  obtain ⟨ir,no⟩ := (u _).mp iu
  have e : A = i := by
    apply M.laws.ext
    intro y
    constructor
    · intro a
      rcases o.2.2 _ _ ir (s _ a) with rfl|l|l
      · exact (no a).elim
      · exact (no (t _ a _ l)).elim
      exact l
    exact fun m => Classical.byContradiction fun bad => k _ m ((u _).mpr ⟨o.1 _ ir _ m,bad⟩)
  exact e.symm ▸ ir
end Capacity
end IU13B1.Neeman
