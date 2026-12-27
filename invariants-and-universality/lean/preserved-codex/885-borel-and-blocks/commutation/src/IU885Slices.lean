import IU885Canonical
import IU884Whole

/-! §8.8.5, first step of the printed proof. Instantiate the public whole
lemma on actual internal singleton lists. Keep the fair event in the same
model and recover the simultaneous graph of its uniquely determined values. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {F D Q b : M}

theorem singleton_slice (ad : AD M) (s : Degrees D) (c : Classes Q)
    (g : MapOn F D Q) (t : Tape b) :
    ∃ q E, Target q ∧ Sub E (power ωₘ) ∧ FairAE ωₘ (fun z => z ∈ₘ E) ∧
      ∀ z, z ∈ₘ E → AtJoin F b z q := by
  obtain ⟨a,ha,u⟩ := singleton_list t
  obtain ⟨G,hG,v⟩ := unary_graph s c g
  obtain ⟨q,A,hq,_,k,w⟩ := printed_8_8_4 M ad (num 1) a G (.inr (num_nat 1)) ha hG
  obtain ⟨f,hf,read⟩ := flatten_one M
  obtain ⟨E,e⟩ := separation (power ωₘ) (fun z => ∃ x, x ∈ₘ A ∧ Pull f z x)
    (by iu884_formula)
  refine ⟨q,E,hq,fun _ h => ((e _).mp h).1,?_,?_⟩
  · apply hf.transport_null _ k
    intro x z _ hz p h l
    exact h ((e z).mpr ⟨power_spec.mpr hz,x,l,p⟩)
  intro z hz
  obtain ⟨l,x,hx,p⟩ := (e _).mp hz
  obtain ⟨d,⟨hd,r⟩,j⟩ := w x hx
  obtain ⟨t',r',y,d',u',h,l',o,k'⟩ := r _ ((one_iff _).mpr rfl)
  obtain rfl := ha.2.2 _ _ _ u u'
  obtain rfl := row_unique (row_of_pull hf read (power_spec.mp l) p) h
  obtain ⟨_,d'',n,j'⟩ := (v _ _).mp j
  obtain rfl := hd.2.2 _ _ _ k' n
  exact ⟨y,d',l',o,j'⟩

theorem slices (ad : AD M) (s : Degrees D) (c : Classes Q) (g : MapOn F D Q) :
    ∃ H, UniformSlices F H := by
  apply canonical s c g
  intro b t
  obtain ⟨q,E,u,_,p,h⟩ := singleton_slice ad s c g t
  exact ⟨q,u,fair_mono p (fun z _ => h z)⟩

end InvariantsUniversality.Internal884.Q885
