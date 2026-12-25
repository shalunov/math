import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Atoms

open Filter

namespace InvariantsUniversality.ResidualDetector

universe u w

variable {I : Type w} {B : Type u} [BooleanAlgebra B]

/-- Pointwise complement extends the pinned quotient lattice and
bounded structure on the actual filter germs. -/
instance actualBooleanAlgebraOnGerms (F : Filter I) : BooleanAlgebra (Germ F B) where
  __ := Germ.instDistribLattice
  __ := Germ.instBoundedOrder
  compl := Germ.map (·ᶜ)
  inf_compl_le_bot x :=
    Germ.inductionOn x (fun f => Germ.coe_le.2
      (Filter.Eventually.of_forall (fun _ => BooleanAlgebra.inf_compl_le_bot _)))
  top_le_sup_compl x :=
    Germ.inductionOn x (fun f => Germ.coe_le.2
      (Filter.Eventually.of_forall (fun _ => BooleanAlgebra.top_le_sup_compl _)))
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

theorem actualGerm_mk_sup (F : Filter I) (x y : I → B) :
    ((fun i => x i ⊔ y i : I → B) : Germ F B) = (x : Germ F B) ⊔ (y : Germ F B) := rfl

theorem actualGerm_mk_inf (F : Filter I) (x y : I → B) :
    ((fun i => x i ⊓ y i : I → B) : Germ F B) = (x : Germ F B) ⊓ (y : Germ F B) := rfl

theorem actualGerm_mk_compl (F : Filter I) (x : I → B) :
    ((fun i => (x i)ᶜ : I → B) : Germ F B) = (x : Germ F B)ᶜ := rfl

theorem actualGerm_bot_ne_top (F : Filter I) [NeBot F] [Nontrivial B] :
    (⊥ : Germ F B) ≠ ⊤ := fun h =>
  bot_ne_top (Germ.const_inj.1 h : (⊥ : B) = ⊤)

theorem actualBooleanGerm_nontrivial (F : Filter I) [NeBot F] [Nontrivial B] :
    Nontrivial (Germ F B) :=
  ⟨⟨⊥,⊤,actualGerm_bot_ne_top F⟩⟩

/-- Atomlessness of the actual Boolean ultrapower, using one pointwise
proper nonzero subcut on the ultrafilter-large support of any nonzero germ. -/
theorem actualBooleanUltrapower_atomless (U : Ultrafilter I)
    (hB : ∀ b : B, ¬ IsAtom b) : ∀ b : Germ (U : Filter I) B, ¬ IsAtom b := by
  classical
  intro b
  refine Germ.inductionOn b (fun f => ?_)
  intro hb
  have hNonzero : ∀ᶠ i in U, f i ≠ ⊥ :=
    Ultrafilter.eventually_not.2 (fun h => hb.1 (Germ.coe_eq.2 h))
  have split (i : I) (hi : f i ≠ ⊥) : ∃ c : B, c < f i ∧ c ≠ ⊥ := by
    by_contra hn
    exact hB (f i) ⟨hi,fun c hc => Classical.byContradiction (fun h => hn ⟨c,hc,h⟩)⟩
  let g (i : I) : B := if h : f i ≠ ⊥ then (split i h).choose else ⊥
  have hg : ∀ᶠ i in U, g i < f i ∧ g i ≠ ⊥ := hNonzero.mono (fun i hi => by
    simpa only [g,dite_eq_left hi] using (split i hi).choose_spec)
  have hlt : (g : Germ (U : Filter I) B) < (f : Germ (U : Filter I) B) := by
    refine lt_of_le_not_ge (Germ.coe_le.2 (hg.mono (fun _ hh => hh.1.le))) (fun hge => ?_)
    obtain ⟨_,h,h'⟩ := (hg.and (Germ.coe_le.1 hge)).exists
    exact h.1.not_ge h'
  have hgbot : (g : Germ (U : Filter I) B) ≠ ⊥ := fun h => by
    obtain ⟨_,hs,he⟩ := (hg.and (Germ.coe_eq.1 h)).exists
    exact hs.2 he
  exact hgbot (hb.2 _ hlt)

end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actualBooleanUltrapower_atomless
