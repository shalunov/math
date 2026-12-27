import IU863BoardBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


/-- The original internal obstruction is impossible for every internal arity. -/
theorem _root_.IU863.Labels.no_undecoded (M : Model.{u}) (ad : AD M)
    (n : N M) (G : M.obj) (C E : Real M) : ¬Undecoded M n G C E :=
  fun h => no_excess M (finite_excess_of_undecoded M ad h _ _)

/-- One actual listed degree computes its input under the original
same-model local hypotheses. No choice of degree representatives is added. -/
theorem _root_.IU863.Labels.listed_computes (M : Model.{u}) (ad : AD M)
    {n : N M} {G : M.obj} {C E : Real M}
    (n0 : 0 < n) (b : Borel G C) (s : Small E) (p : AE (Good E))
    (u : ∀ t : Real M, ∃ a, Good E a ∧ ¬ TLe a t)
    (v : ∀ a y, Good E a → Rel G a y →
      ∀ i j, i < n → j < n → degree (col y i) = degree (col y j) → i = j)
    (x : Match E G n) (y : CountableFibers E G n)
    (z : ∀ a b r t i j, IU863.Labels.Tagged E G n a r i → IU863.Labels.Tagged E G n b t j →
      degree r = degree t → degree a = degree b) :
    ∃ a r i, IU863.Labels.Tagged E G n a r i ∧ TLe a r := by
  apply Classical.byContradiction; intro h
  exact no_undecoded M ad n G C E
    ⟨n0,b,s,p,u,v,x,y,z,fun a r i g t => h ⟨a,r,i,g,t⟩⟩

/-- The second assertion on the same failure cone, for every fixed c. -/
theorem _root_.IU863.inverse_fibers_no_finite_selection {f : Real M → M.obj} {b : Real M}
    (ad : AD M) (hf : DMap f) (ht : DegreeValued f) (hp : Push f)
    (above : ∀ x, TLe b x → Failure f x) (c : Real M) :
    ¬∃ h : Real M → M.obj, DMap h ∧ AE (Success f h b c) := by
  rintro ⟨h,d,t⟩
  exact no_excess M (finite_excess_of_selector ad hf ht hp above d t _ _)

/-- Inverse fibers, both clauses with a common input threshold. -/
theorem _root_.IU863.printed_inverse_fibers_8_6_3 : ∀ M : Model.{u}, IU863.Printed M := by
  intro M ad f hf ht hp
  obtain ⟨w,g⟩ := noncomputation ad hf ht hp
  exact ⟨w,fun b l => ⟨inverse_fibers_nonempty ad hf ht hp b,
    inverse_fibers_no_finite_selection ad hf ht hp (fun x t => g x (l.trans t))⟩⟩
end IU863.Labels.Walsh
end
