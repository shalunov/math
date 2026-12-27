import IU332Whole
open IU16410 IU823FO IU311Internal IU332AD
universe u
set_option pp.universes true
set_option pp.proofs false
set_option format.width 124
#check IU311Internal.printed_canonical_3_1_1
set_option pp.universes false
#print IU311Internal.Printed311AD
#print IU311Internal.Sections
#print IU823FO.AD
#print IU311Internal.On
#print IU311Internal.Injects
#print IU311Internal.Cantor
#print IU311Internal.Xh
#print IU311Internal.X
#print IU332AD.XS
#print IU332AD.Emb
#print IU332AD.HC
#print IU332AD.Host
#print IU332AD.Anc
#print IU332AD.rk
#print IU332AD.At
#print IU332AD.Eval
#print IU332AD.layer
#print IU332AD.Incl
#print IU332AD.Diff
#print IU332AD.First
#print IU332AD.first
#print IU332AD.Edge
#print IU332AD.Comp
#print IU332AD.Induced
#print IU332AD.Enum
#print IU332AD.Unordered
#print IU332AD.Families
#print IU332AD.Lists
#print IU332AD.Same
#print IU332AD.Codes
#print IU332AD.Lift
#print IU332AD.Size
#print IU332AD.Path
#print IU332AD.Reach
#print IU332AD.bit
#print IU332AD.bit.S₃
#print IU332AD.color
#print IU332AD.tag
#print IU332AD.chain
#print IU332AD.width
#print IU332AD.rows
#print IU332AD.Below
#print IU332AD.Onto
#print IU332AD.Coloring
#print IU332AD.GraphReading
#print IU332AD.Composite
#check IU332AD.unary_block
#check IU332AD.free_copy
#check IU332AD.uniform
#check IU332AD.actual_list
#check IU332AD.every_copy
#check IU332AD.bit_paths
#check IU332AD.component_size
#check IU332AD.realize
#check IU332AD.cantor_onto_X
#check IU332AD.countable_arity_AD
#check (show ∀ (M : IU823FO.Model.{u}), IU823FO.AD M → ∀ Y h : M.obj,
    (On M Y h ∧ Injects M Y h ∧
      ∀ y, M.mem y Y → ∃ T j, M.isTrans T ∧ M.mem (read M h y) T ∧
        On M T j ∧ Injects M T j ∧ ∀ t, M.mem t T → M.mem (read M j t) M.omega) →
    ∃ C,
      (On M (Families M Y) C ∧
        (∀ F, Unordered M Y F → M.mem (read M C F) (M.power M.omega)) ∧
        (∃ L, Lift M Y (M.power M.omega) C L) ∧
        ∀ g, (On M (XS M) g ∧ Injects M (XS M) g ∧
          ∀ s, M.mem s (XS M) → M.mem (read M g s) Y) →
          ∀ z, M.mem z (M.power M.omega) →
          ∃ F, (M.sub F Y ∧ (∃ p, Enum M p F) ∧ ∃ j, Emb M M.omega F j) ∧
             (∀ y, M.mem y F → ∃ s, X M s ∧ read M g s = y) ∧ read M C F = z) ∧
      GraphReading M Y h C ∧
      (∀ Z π, (On M (Cantor M) π ∧
          (∀ x, M.mem x (Cantor M) → M.mem (read M π x) Z) ∧
          ∀ y, M.mem y Z → ∃ x, M.mem x (Cantor M) ∧ read M π x = y) →
        ∃ D, Coloring M Y Z D ∧
          ∀ F, Unordered M Y F → read M D F = read M π (read M C F)) ∧
      ∃ π, Onto M (Cantor M) (XS M) π ∧
        ∃ D, Coloring M Y (XS M) D ∧
          ∀ F, Unordered M Y F → read M D F = read M π (read M C F)
    from @IU332AD.countable_arity_AD.{u})
#print axioms IU332AD.countable_arity_AD
