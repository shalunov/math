import Evaluation824
import Pigeon824
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace Brief824.Circuit
universe u
variable {M : Sets.{u}}
theorem correct_of_output {p x r V E A B : M.obj} (h : ZF M) (recE : records M p E)
    (lab : labels M x r A B) (out : output M E A B V V) :
    correct M p x r V := by
  refine ⟨fun i hv => ((out i).mp hv).1,?_⟩
  intro a k i u
  have ni := u.2.2.1
  constructor
  · intro hi
    rcases ((out i).mp hi).2 with bit|⟨gate,no⟩
    · obtain ⟨b,l,t,read⟩ := (lab.1 _).mp bit
      obtain ⟨rfl,rfl⟩ := Address.unique h u t
      exact read.elim Or.inl fun t => .inr (.inl t)
    · obtain ⟨b,l,t,ng⟩ := (lab.2 _).mp gate
      obtain ⟨rfl,rfl⟩ := Address.unique h u t
      refine .inr (.inr ⟨ng,?_⟩)
      intro w ew hw
      have nw := ((out w).mp hw).1
      exact no w nw ((recE _ _ ni nw).mpr ew) hw
  · intro e
    apply (out _).mpr
    refine ⟨ni,?_⟩
    rcases e with b | b | ⟨ng,f⟩
    · exact .inl ((lab.1 i).mpr ⟨a,k,u,.inl b⟩)
    · exact .inl ((lab.1 i).mpr ⟨a,k,u,.inr b⟩)
    · exact .inr ⟨(lab.2 i).mpr ⟨a,k,u,ng⟩,
        fun w nw tw => f _ ((recE i w ni nw).mp tw)⟩

/-- Internal existence and uniqueness of the truth set satisfying every
node equation in the original candidate. No restriction on external height. -/
theorem semantics (h : ZF M) {p x r : M.obj} (hp : code M p) (hx : real M x) (hr : real M r) :
    ∃ V, correct M p x r V ∧ ∀ W, correct M p x r W → W = V := by
  obtain ⟨E,e⟩ := h.graph_exists hp.1
  obtain ⟨A,B,lab⟩ := labels_exist h hx hr
  have wf := (code_record hp.1 e).mp hp
  obtain ⟨V,v⟩ := fixed h wf A B
  exact ⟨V,correct_of_output h e lab v,
    fun _ w => unique h wf (output_of_correct h e lab w) v⟩

theorem all_tests (h : ZF M) {p x r : M.obj} (hp : code M p) (hx : real M x) (hr : real M r) :
    ∃ V, correct M p x r V ∧ ∀ k, eval M p x r k ↔ ∃ t, idx M M.two k t ∧ M.mem t V := by
  obtain ⟨V,v,uniqueV⟩ := semantics h hp hx hr
  refine ⟨V,v,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨W,t,sub,ind,ht,w⟩
    exact ⟨t,ind,uniqueV W ⟨sub,w⟩ ▸ ht⟩
  · rintro ⟨t,ind,ht⟩
    exact ⟨V,t,v.1,ind,ht,v.2⟩
end Brief824.Circuit
