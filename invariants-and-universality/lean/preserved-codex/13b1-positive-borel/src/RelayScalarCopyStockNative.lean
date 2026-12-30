import RelayScalarCopyMapRosterNative
import RelayScalarTwoSourceCopyNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- The original pair of quotient evaluations determines the graph of the
elementary copy, with the predecessor acting on its own function stock. -/
theorem actual_scalar_copy_graph_from_seed_quotients
    {κ η H J Y Y' p q D A F S T T' f f' : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (pre : Elementary M (M.app H κ) (M.app J η) p)
    (issuer : Elementary M Y Y' q) (yt : M.isTrans Y)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (dx : M.mem D (M.app H κ)) (ax : M.mem A (M.app H κ)) (sx : M.mem S (M.app H κ))
    (dy : M.mem (M.power D) Y) (fy : M.mem F Y)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R)
    (I : ExactSeedQuotient M D F A S T f)
    (I' : ExactSeedQuotient M (M.app p D) (M.app q F) (M.app p A) (M.app p S) T' f')
    (uf : SeedUltra M D F) (uf' : SeedUltra M (M.app p D) (M.app q F))
    (a0 : ∃ a, M.mem a A) :
    ∃ k, Elementary M T T' k ∧ ScalarCopyGraphCode M f f' p k := by
  obtain ⟨k,ek,read⟩ := actual_scalar_two_source_copy_from_quotients h v h' v'
    pre issuer yt fix dx ax sx dy fy agree I I' uf uf' a0
  have tx := v.trans h.1.1 (at_top _ _)
  have into g (gs : M.mem g S) : M.mem (M.app p g) (M.app p S) :=
    (pre.mem_iff (tx _ sx _ gs) sx).mpr gs
  exact ⟨k,ek,scalar_copy_graph_from_exact_read I.map I'.map I.onto pre.1
    (tx _ sx) into ek.1 read⟩

/-- The issuer and the seed may vary with the support. The two quotient
rosters and the predecessor are fixed throughout the construction. -/
theorem actual_indexed_scalar_copy_map_from_seed_quotients
    {κ η H J p I L L' Q Q' U U' B B' : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (pre : Elementary M (M.app H κ) (M.app J η) p)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (qm : M.Map Q I U) (qm' : M.Map Q' I U')
    (bd : ∀ i, M.mem i I → M.sub (M.app L i) B)
    (bd' : ∀ i, M.mem i I → M.sub (M.app L' i) B')
    (seeds : ∀ i, M.mem i I → ∃ Y Y' q D A F S,
      Elementary M Y Y' q ∧ M.isTrans Y ∧
      M.mem D (M.app H κ) ∧ M.mem A (M.app H κ) ∧ M.mem S (M.app H κ) ∧
      M.mem (M.power D) Y ∧ M.mem F Y ∧
      (∀ R, M.sub R D → M.app p R = M.app q R) ∧
      ExactSeedQuotient M D F A S (M.app L i) (M.app Q i) ∧
      ExactSeedQuotient M (M.app p D) (M.app q F) (M.app p A) (M.app p S)
        (M.app L' i) (M.app Q' i) ∧
      SeedUltra M D F ∧ SeedUltra M (M.app p D) (M.app q F) ∧ ∃ a, M.mem a A) :
    ∃ W N, M.Map N I W ∧
      ∀ i, M.mem i I → Elementary M (M.app L i) (M.app L' i) (M.app N i) ∧
        ScalarCopyGraphCode M (M.app Q i) (M.app Q' i) p (M.app N i) := by
  refine actual_indexed_scalar_copy_map qm qm' bd bd' ?_
  intro i ii
  obtain ⟨Y,Y',q,D,A,F,S,issuer,yt,dx,ax,sx,dy,fy,agree,old,new,uf,uf',a0⟩ := seeds _ ii
  exact actual_scalar_copy_graph_from_seed_quotients h v h' v' pre issuer yt fix
    dx ax sx dy fy agree old new uf uf' a0

end IU13B2.Dyadic.InternalTree.Loom.RankSets
