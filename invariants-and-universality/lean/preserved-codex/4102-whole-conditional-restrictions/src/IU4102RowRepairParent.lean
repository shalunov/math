import IU4102RowRepairMove

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M} {T R S' f g h : M.obj} {a b p q : N M}

open IU4101ActualAddressDepth IU4101PhysicalConeAction IU4101LimitLocation

/-- A one-sided test suffices because the existence of a physical parent
at a rank does not depend on the slot. -/
theorem siblingsOfParent (s : Setting M)
    (same : ∀ (j : M.obj) (n : N M), PhysicalParent M.omega s.P.a s.L s.W i a.v j n.v →
      PhysicalParent M.omega s.P.a s.L s.W i b.v j n.v) :
    Siblings M.omega s.P.a s.L s.W i a.v b.v := by
  intro j x
  constructor
  · intro p
    exact same j ⟨x,(s.trees.parentType p).2.1⟩ p
  intro p
  let n : N M := ⟨x,(s.trees.parentType p).2.1⟩
  obtain ⟨m,q⟩ := IU4101Chart.sibling_parent s (k:=b) (n:=n) p a
  exact (s.trees.siblings s.P.H q (same j m q) j x).mpr p

/-- Exactly the common initial address, before the free digit, determines
the parent fibre. For an unaddressed rank the test is vacuous. -/
theorem siblingsIffAddress (s : Setting M) (i : M.obj) (a b : N M) :
    Siblings M.omega s.P.a s.L s.W i a.v b.v ↔
      ∀ (u : M.obj) (d : N M), M.mem u s.P.a → IU4102.rel s.L u d.v i →
        IU4101SubtreeWordSwap.initial (slotWord s.W i a) d =
        IU4101SubtreeWordSwap.initial (slotWord s.W i b) d := by
  constructor
  · intro sib u d ua di
    by_cases zero : d = 0
    · subst d
      exact root_common_prefix (P:=s.P) s.trees ua di a b
    obtain ⟨_,j,m,_,_,_,p⟩ := exact_parent_exists (P:=s.P) s.trees ua d di a zero
    exact common_parent_prefix (P:=s.P) s.trees ua di p ((sib j m.v).mp p)
  intro same
  apply siblingsOfParent s
  intro j m p
  obtain ⟨u,ua,d,di,dj⟩ := IU4101Chart.depth_of_parent s p
  obtain ⟨n,q⟩ := IU4101Chart.sibling_parent s p b
  obtain ⟨_,_,pa⟩ := read_physical_parent s.trees ua di p
  obtain ⟨_,_,qb⟩ := read_physical_parent s.trees ua di q
  obtain ⟨c,jc,gc,_,_⟩ := s.trees.words.slots u d.v j (S d).v ua dj (IU4101FrozenAncestors.original_succ d)
  rw [same _ _ ua di,word_bank_read s.trees.words jc] at pa
  rw [word_bank_read s.trees.words jc] at qb
  exact IU4103.unique gc qb pa ▸ q

#print axioms siblingsOfParent
#print axioms siblingsIffAddress
end IU4102Physical
