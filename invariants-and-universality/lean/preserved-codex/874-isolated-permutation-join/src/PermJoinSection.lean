import ChartNonempty874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z D E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

include z
/-- Direct elimination in the expanded language of the two failing sections.
The implication holds for every pair, even before restricting to tail sets. -/
theorem no_failed_sections (ad : AD M) (hc : maps M M.omega M.two C)
    (hi : finite M I) (ne : ∃ i, M.mem i I) (hz : maps M I C Z)
    (c : ∀ w, M.mem w F ↔ M.mem w Z ∧ ¬ M.mem w E) :
    ¬ ((¬ ∃ U T, OpenEvent M C I U ∧ KF M T ∧ (∃ t, M.mem t T) ∧
          (∀ n, M.mem n M.omega → ∀ A X H S, Level M C I U n A X →
            (∀ x, M.mem x H ↔ M.mem x X ∧ ¬ M.mem x A) →
            product M H T S → M.AtMost X S) ∧
          ∀ x, M.mem x Z → ¬ M.mem x U → M.mem x E) ∧
       (¬ ∃ U T, OpenEvent M C I U ∧ KF M T ∧ (∃ t, M.mem t T) ∧
          (∀ n, M.mem n M.omega → ∀ A X H S, Level M C I U n A X →
            (∀ x, M.mem x H ↔ M.mem x X ∧ ¬ M.mem x A) →
            product M H T S → M.AtMost X S) ∧
          ∀ x, M.mem x Z → ¬ M.mem x U → M.mem x F)) := by
  rintro ⟨noE,noF⟩
  obtain ⟨U,T,u,t,e,m,p|p⟩ := Link.nonempty_sections z ad hc hi ne hz c
  · exact noE ⟨U,T,u,t,e,m,p⟩
  · exact noF ⟨U,T,u,t,e,m,p⟩

/-- Construct both pullbacks on the original internal quotient, with a shared
finite multiplier and a lower bound at every model-natural cut. -/
theorem quotient_sections (ad : AD M) (hc : maps M M.omega M.two C)
    (hi : finite M I) (ne : ∃ i, M.mem i I) (hr : ConullFamily M C I Z R)
    (hq : Quotient M C I G Q) (hf : M.Map f Z Q) (hs : M.sub D Q) :
    ∃ B E F U T, (∀ o, M.mem o B ↔ M.mem o Q ∧ ¬ M.mem o D) ∧
      (∀ o, M.mem o D ∨ M.mem o B ↔ ∃ x, tuple M C I x ∧ orbit M C I G x o) ∧
      M.sub E Z ∧ M.sub F Z ∧
      (∀ x, M.mem x Z → (M.mem x E ↔ M.mem (M.app f x) D) ∧
        (M.mem x F ↔ M.mem (M.app f x) B)) ∧
      (∀ x, M.mem x F ↔ M.mem x Z ∧ ¬ M.mem x E) ∧
      OpenEvent M C I U ∧ KF M T ∧ (∃ t, M.mem t T) ∧
      (∀ n, M.mem n M.omega → ∀ A X H S, Level M C I U n A X →
        (∀ x, M.mem x H ↔ M.mem x X ∧ ¬ M.mem x A) →
        product M H T S → M.AtMost X S) ∧
      ((∀ x, M.mem x Z → ¬ M.mem x U → M.mem x E) ∨
       (∀ x, M.mem x Z → ¬ M.mem x U → M.mem x F)) := by
  obtain ⟨B,hb⟩ := z.complement Q D
  obtain ⟨E,se,e⟩ := z.preimage hf D
  obtain ⟨F,sf,k⟩ := z.preimage hf B
  have c (x) : M.mem x F ↔ M.mem x Z ∧ ¬ M.mem x E := by
    by_cases m : M.mem x Z
    · rw [k _ m,hb,e _ m,and_iff_right m,and_iff_right (hf.2 _ m).1]
    · exact ⟨fun u => False.elim (m (sf _ u)),fun u => False.elim (m u.1)⟩
  obtain ⟨U,T,u,t,n,p⟩ := Link.nonempty_sections z ad hc hi ne hr.1 c
  refine ⟨B,E,F,U,T,hb,?_,se,sf,fun x m => ⟨e x m,k x m⟩,c,u,t,n,p⟩
  intro o
  rw [← hq,hb]
  exact ⟨fun v => v.elim (hs o) And.left,
    fun m => (Classical.em (M.mem o D)).imp_right (fun v => ⟨m,v⟩)⟩
end IU874.PermJoin
