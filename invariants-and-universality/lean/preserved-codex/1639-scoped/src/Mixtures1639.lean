import Sections1639

/-! A pair may be glued along any Boolean cut. Extend a group to the
group of all functions on conditions, with equality on a dense set of
refinements. Constant sections retain their exact prior truth values. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {B G : Type u} [CompleteBooleanAlgebra B] [Group G]

def eventual (f : B → B) : B := ⨆ d : {d : B // ∀ t ≤ d, t ≤ f t}, d.val

theorem eventual_of {d : B} {f : B → B} (h : ∀ t ≤ d, t ≤ f t) : d ≤ eventual f :=
  le_iSup_of_le ⟨d,h⟩ le_rfl

theorem eventual_mono {f g : B → B} (h : ∀ t, f t ≤ g t) : eventual f ≤ eventual g :=
  iSup_le fun d => eventual_of fun t ht => (d.property t ht).trans (h t)

theorem eventual_inf {f g k : B → B} (h : ∀ t, f t ⊓ g t ≤ k t) :
    eventual f ⊓ eventual g ≤ eventual k := by
  unfold eventual
  rw [iSup_inf_eq]
  refine iSup_le fun a => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun b => eventual_of fun t ht => ?_
  exact (le_inf (a.property t (ht.trans inf_le_left))
    (b.property t (ht.trans inf_le_right))).trans (h t)

def EqValue.mix (D : EqValue B G) : EqValue B (B → G) where
  eq x y := eventual (fun t => D.eq (x t) (y t))
  refl _ := top_unique (eventual_of fun _ _ => le_top.trans (D.refl _).ge)
  symm a b := congrArg eventual (funext fun t => D.symm (a t) (b t))
  trans _ _ _ := eventual_inf fun _ => D.trans _ _ _
  mul _ _ _ _ := eventual_inf fun _ => D.mul _ _ _ _
  inv _ _ := eventual_mono fun _ => D.inv _ _

theorem EqValue.pure (D : EqValue B G) (a b : G) :
    D.mix.eq (fun _ => a) (fun _ => b) = D.eq a b :=
  le_antisymm (iSup_le fun d => d.property d.val le_rfl) (eventual_of fun _ h => h)

theorem mix_models {D : EqValue B G} {V : ℕ → B} {p : B}
    (h : SectionModels p V D) : SectionModels p V D.mix := by
  intro e v
  refine eventual_of fun t ht => ht.trans ?_
  let m := Pi.evalMonoidHom (fun _ : B => G) t
  change _ ≤ D.eq (m (e.1.eval v)) (m (e.2.eval v))
  rw [GroupWord.eval_map,GroupWord.eval_map]
  exact h _ _

theorem glue (D : EqValue B G) (a b : G) (d : B) :
    ∃ x : B → G, d ≤ D.mix.eq x (fun _ => a) ∧ dᶜ ≤ D.mix.eq x (fun _ => b) := by
  classical
  refine ⟨fun t => if t ≤ d then a else b, eventual_of fun t ht => ?_,
    eventual_of fun t ht => ?_⟩
  · simp only [ite_eq_left ht,D.refl]
    exact le_top
  · by_cases hu : t ≤ d
    · exact ((le_inf hu ht).trans_eq inf_compl_eq_bot).trans bot_le
    · simp only [ite_eq_right hu,D.refl]
      exact le_top
end IU1639
