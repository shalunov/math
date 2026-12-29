import RR.ModelA43

/-! Independent statement audit on arbitrary, possibly nonstandard, models. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
namespace Printed
universe u

theorem degrees :
    ∀ M : Model.{u}, AD M → DC M →
    ∀ H : M.obj,
    (∀ x : Real M, ∃ y : Real M, ∀ z, M.mem (M.ordered (degree x) z) H ↔ z = degree y) →
    (∃ b : Real M, ∀ x, TLe b x → ∃ y, read M H (degree x) = degree y ∧
        TLe x y ∧ ¬TLe y x) →
    (∃ c : Real M, ∀ x, TLe c x → ∃ y r : Real M, read M H (degree x) = degree y ∧
        TLe r y ∧ MartinLof x r) ∧
    ((∃ d : Real M, ∀ x, TLe d x → ∃ y, read M H (degree x) = degree y ∧
        ∃ e : N M, ∀ i, bit y i = 1 ↔ Halts x (cp e i)) →
      ∃ h : Real M, ∀ x, TLe h x → read M H (degree x) = degree (jump x)) :=
  RR.Internal.ad_degree

def onInputs : Prop :=
  ∀ M : Model.{u}, AD M → DC M →
  ∀ F : Real M → M.obj,
    ((∃ s, ∀ z, M.mem z s ↔ ∃ x : Real M, z = M.ordered x.v (F x)) ∧
      (∀ x, ∃ y, F x = degree y) ∧ (∀ x y, degree x = degree y → F x = F y)) →
    (∃ b, ∀ x, TLe b x → ∃ y, F x = degree y ∧ TLe x y ∧ ¬TLe y x) →
    (∃ c, ∀ x, TLe c x → ∃ y r, F x = degree y ∧ TLe r y ∧ MartinLof x r) ∧
    ((∃ d, ∀ x, TLe d x → ∃ y, F x = degree y ∧
        ∃ e : N M, ∀ i, bit y i = 1 ↔ Halts x (cp e i)) →
      ∃ h, ∀ x, TLe h x → F x = degree (jump x))

example : onInputs.{u} := RR.Internal.ad
example : onInputs.{u} := RR.Internal.ad_via_law

end Printed

#check RR.Internal.recovery
#check RR.Internal.extraction
#check RR.Internal.shared_recovery
#check RR.Internal.select_common
#check RR.Internal.Cubical.tape_choice
#check RR.Internal.Cubical.positive_bump_names
#check RR.Internal.Assembly.tape_without_represented
#check RR.Internal.cofinal_random
#check RR.Internal.no_recovered_failure
#check RR.Internal.degree_graph_iff
#check RR.Internal.graph_iff
#check RR.Internal.ad
#check RR.Internal.ad_degree
#check RR.Internal.ad_via_law
#check Printed.degrees
#print axioms RR.Internal.recovery
#print axioms RR.Internal.extraction
#print axioms RR.Internal.shared_recovery
#print axioms RR.Internal.select_common
#print axioms RR.Internal.Cubical.tape_choice
#print axioms RR.Internal.Cubical.positive_bump_names
#print axioms RR.Internal.Assembly.tape_without_represented
#print axioms RR.Internal.cofinal_random
#print axioms RR.Internal.no_recovered_failure
#print axioms RR.Internal.degree_graph_iff
#print axioms RR.Internal.graph_iff
#print axioms RR.Internal.ad
#print axioms RR.Internal.ad_degree
#print axioms RR.Internal.ad_via_law
#print axioms Printed.degrees
