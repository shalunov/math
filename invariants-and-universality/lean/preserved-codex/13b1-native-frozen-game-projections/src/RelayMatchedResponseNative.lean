import RelayInternalStrategyNative
set_option autoImplicit false
set_option warningAsError true

open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

def LeadResponseBit (V : ZFCModel.{0}) (q : Formula) (p : Nat → V.obj)
    (x n : V.obj) : Prop :=
  ∃ a, InternalPrefix V n x a ∧ q.holds V.mem (push a (push n p))

theorem lead_response_same_history {V : ZFCModel.{0}} {q : Formula} {p : Nat → V.obj}
    {x y n : V.obj} (h : ∀ j, V.mem j n → (V.mem j x ↔ V.mem j y)) :
    LeadResponseBit V q p x n ↔ LeadResponseBit V q p y n := by
  constructor
  · rintro ⟨a,u,v⟩
    exact ⟨a,fun j => (u j).trans (and_congr_right (h j)),v⟩
  · rintro ⟨a,u,v⟩
    exact ⟨a,fun j => (u j).trans (and_congr_right (fun r => (h j r).symm)),v⟩

theorem internal_lead_response_causal (V : ZFCModel.{0}) (q : Formula) (p : Nat → V.obj) :
    (∀ x, ∃ b, V.mem b (V.power V.omega) ∧ ∀ n,
      V.mem n V.omega → (V.mem n b ↔ LeadResponseBit V q p x n)) ∧
    ∀ x y b c n, V.mem n V.omega →
      (∀ k, V.mem k V.omega → (V.mem k b ↔ LeadResponseBit V q p x k)) →
      (∀ k, V.mem k V.omega → (V.mem k c ↔ LeadResponseBit V q p y k)) →
      (∀ j, V.mem j n → (V.mem j x ↔ V.mem j y)) →
      (V.mem n b ↔ V.mem n c) := by
  constructor
  · intro x
    obtain ⟨b,hb,h⟩ := internal_lead_response V q p x
    refine ⟨b,hb,fun n hn => ?_⟩
    obtain ⟨a,ha,only⟩ := InternalPrefix.exists_unique V n x
    exact (h _ hn _ ha).trans ⟨fun e => ⟨a,ha,e⟩,fun ⟨d,j,e⟩ => only d j ▸ e⟩
  · intro x y b c n hn hb hc hist
    exact (hb _ hn).trans ((lead_response_same_history hist).trans (hc _ hn).symm)

end IU13B2.Dyadic.InternalTree.Loom
