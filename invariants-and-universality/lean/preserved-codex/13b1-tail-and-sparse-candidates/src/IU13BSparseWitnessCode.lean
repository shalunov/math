import IU13BSparseOmegaOne

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


def Spells (j : Inclusion V M) (w : Stock V) {Z : Set V.obj}
    (z : Generic (tripleOrder w) Z) (h X : V.obj) (r : M.obj) :=
  real M r ∧ ∃ W, SyntaxTree.Represents M M.omega (C M) (j.j h) M.empty (M.succ M.one) M.empty r W ∧
    ∀ x y, real V x → real V y →
      (Ext (factor_first z)).atPair (IU13B2.Dyadic.F (factor_first z))
        (ck (factor_first z) x) (ck (factor_first z) y) →
      (M.mem (j.j x) W ↔ V.atPair X x y)

theorem spell_iff (z : Generic (tripleOrder w) Z) (B₀ : Presentation (tripleOrder w))
    (u : Inclusion V M) (j : Inclusion (extension B₀ z) M)
    (k : ∀ x, j.j ((checkInclusion B₀ z).j x) = u.j x)
    (p : Pairing V H) :
    TripleEvent V w z B₀ X ↔ ∃ r, Spells u w z H X (j.j r) := by
  let b := checkInclusion B₀ z
  let E := extension B₀ z
  constructor
  · rintro ⟨t,B,W,top,s,i,tr⟩
    obtain ⟨r,h,y⟩ := SyntaxTree.encode (pairing_image b p) (Candidate.tags E)
      ((SyntaxTree.characterization top s _).mp i)
    obtain ⟨W',v,d⟩ := SyntaxTree.upward j (pairing_image b p) (Candidate.tags E) y
    refine ⟨r,real_image j h,W',?_,?_⟩
    · dsimp only [b,E] at v
      rw [k,j.succ,show j.j (extension B₀ z).one = M.one from by
        unfold Sets.one; rw [j.succ,j.zero],j.zero] at v
      exact v
    intro x y hx hy a
    have h₀ := d _ (real_image b hx)
    rw [←k]
    exact h₀.trans (tr _ _ hx hy a)
  rintro ⟨r,_,W,v,tr⟩
  obtain ⟨t,B,Y,top,s,i,d⟩ := RealRun.recover b u j k p v
  refine ⟨t,B,Y,top,s,i,?_⟩
  intro x y hx hy a
  have q := d _ (real_image b hx)
  have b₀ := tr _ _ hx hy a
  rw [←k x] at b₀
  exact q.symm.trans b₀

end IU13B1.Sparse
