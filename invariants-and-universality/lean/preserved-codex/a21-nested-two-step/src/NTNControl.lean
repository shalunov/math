import NTNHistory

/-! A continuous change of the input code for the first two positive events.
The groups and all branch tests refer to the original tree. The extra leaf
only carries the birth bit to position one of the geometric input. -/
noncomputable section
open Function Filter Topology
namespace ToralAbC.Nested.History
open Symbolic Branch

def birthBit (T : Trees) : Bool := decide ((second T).length = 2)

theorem next_agrees {T S : Trees} (k : ℕ)
    (h : ∀ i ≤ next T k, bits S i = bits T i) : next S k = next T k := by
  obtain ⟨hl,hp,hb⟩ := next_spec T k
  have he := next_min S k hl ⟨hp,(h _ le_rfl).trans hb⟩
  obtain ⟨hl',hp',hb'⟩ := next_spec S k
  exact le_antisymm he (next_min T k hl' ⟨hp',(h _ he).symm.trans hb'⟩)

theorem active_agrees {T S : Trees} (k : ℕ)
    (h : ∀ i ≤ active T k, bits S i = bits T i) : active S k = active T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := (active_increasing T).monotone (Nat.le_succ k)
    rw [active,ih (fun i hi => h i (hi.trans hh))]
    exact next_agrees _ h

theorem active_local (T : Trees) (k : ℕ) : ∀ᶠ S in 𝓝 T, active S k = active T k := by
  let N := active T k + 1
  have hc : Continuous (fun S : Trees => cut (bits S) N) :=
    continuous_pi fun i => (continuous_apply i.val).comp bits_continuous
  have ho : IsOpen ({cut (bits T) N} : Set (Word Bits N)) := isOpen_discrete _
  filter_upwards [(ho.preimage hc).mem_nhds (show cut (bits T) N ∈
    ({cut (bits T) N} : Set (Word Bits N)) from Set.mem_singleton _)] with S hs
  exact active_agrees k fun i hi =>
    congrFun (show cut (bits S) N = cut (bits T) N from hs) ⟨i,Nat.lt_succ_of_le hi⟩

theorem birth_continuous : Continuous birthBit := by
  refine continuous_iff_continuousAt.mpr fun T => ?_
  have hh : birthBit =ᶠ[𝓝 T] fun _ => birthBit T := by
    filter_upwards [active_local T 2] with S hs
    simp [birthBit,second,hs];rfl
  exact tendsto_const_nhds.congr' hh.symm

def codeAt (T : Trees) : List ℕ → Bool
  | [] => true
  | 0::l => if l = [] then birthBit T else false
  | (a+1)::l => T.val (a::l)

def control (T : Trees) : Trees := by
  refine ⟨codeAt T,?_,?_⟩
  · rintro (_|⟨_|a,l⟩) v h
    · rfl
    · simp [codeAt] at h ⊢
      exact ⟨h.1.1,h.2⟩
    · exact T.property.1 (a::l) v h
  · rintro (_|n)
    · exact ⟨[],rfl,rfl⟩
    obtain ⟨l,hl,hT⟩ := T.property.2 (n+1)
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨(a+1)::l,hl,hT⟩

theorem control_continuous : Continuous control := by
  apply Continuous.subtype_mk
  refine continuous_pi ?_
  rintro (_|⟨_|a,l⟩)
  · exact continuous_const
  · cases l
    · exact birth_continuous
    · exact continuous_const
  · exact (continuous_apply (a::l)).comp continuous_subtype_val

theorem control_reads (T : Trees) : bits (control T) 1 = birthBit T := by
  have h : node 1 = [0] := by
    rw [show (1 : ℕ) = Encodable.encode ([0] : List ℕ) by rfl];simp [node]
  unfold bits;rw [h];rfl

theorem control_inj : Injective control := by
  intro T S he
  apply Subtype.ext
  funext l
  cases l with
  | nil =>
    have h (T : Trees) : T.val [] = true := by
      obtain ⟨u,_,hu⟩ := T.property.2 0
      exact T.property.1 [] u hu
    exact (h T).trans (h S).symm
  | cons a l => exact congrArg (fun t : Trees => t.val ((a+1)::l)) he

end ToralAbC.Nested.History
