import IU1772UniformProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def dropZero (n : ZFSet.{u}) := n \ ({∅} : ZFSet.{u})

theorem room (W : Space M) (om : O ∈ M) (o : Digits O)
    (nm : n ∈ M) (on' : O ⊆ n) :
    dropZero n ∈ M ∧ Below M n (dropZero n) := by
  have d : dropZero n ∈ M := diff_mem W nm (singleton_mem W (W.down om (o.mem 0)))
  have dz (k : Nat) : num (k+1) ∈ dropZero n := by
    refine mem_sdiff.mpr ⟨on' (o.mem _),fun h => ?_⟩
    exact Nat.succ_ne_zero _ (digit_inj (j := 0) (mem_singleton.mp h))
  let R := pairSep (fun x y => (x ∈ O ∧ Step x y) ∨ (x ∉ O ∧ x = y)) n (dropZero n)
  have v := two om nm
  have m : R ∈ M := relation W nm d v _
    (((Test.mem Slot.new.up (parameter v 0).up.up).and (Test.Step W Slot.new.up Slot.new)).or
      ((Test.mem Slot.new.up (parameter v 0).up.up).not.and (Test.eq Slot.new.up Slot.new)))
  have at_nat (k : Nat) {y} (h : pair (num k) y ∈ R) : y = num (k+1) := by
    rcases (rel_pair.mp h).2.2 with ⟨_,s⟩|⟨z,_⟩
    · exact step_one s
    exact (z (o.mem k)).elim
  have at_rest {x y} (p : x ∉ O) (h : pair x y ∈ R) : y = x :=
    (Or.resolve_left (rel_pair.mp h).2.2 fun q => p q.1).2.symm
  refine ⟨d,R,m,⟨rel_sub,?_⟩,?_⟩
  · intro x xn
    by_cases h : x ∈ O
    · obtain ⟨k,rfl⟩ := (o.2 _).mp h
      exact ⟨_,rel_pair.mpr ⟨xn,dz k,.inl ⟨h,num_step k⟩⟩,fun _ => at_nat k⟩
    have xd : x ∈ dropZero n :=
      mem_sdiff.mpr ⟨xn,fun q => h ((mem_singleton.mp q).symm ▸ o.mem 0)⟩
    exact ⟨x,rel_pair.mpr ⟨xn,xd,.inr ⟨h,rfl⟩⟩,fun _ => at_rest h⟩
  intro x y z p q
  by_cases h : x ∈ O
  · obtain ⟨k,rfl⟩ := (o.2 _).mp h
    have r := at_nat k p
    by_cases u : y ∈ O
    · obtain ⟨j,rfl⟩ := (o.2 _).mp u
      exact congrArg num (Nat.succ.inj (digit_inj (r.symm.trans (at_nat j q))))
    exact (u (((at_rest u q).symm.trans r).symm ▸ o.mem _)).elim
  have r := at_rest h p
  by_cases u : y ∈ O
  · obtain ⟨j,rfl⟩ := (o.2 _).mp u
    exact (h ((r.symm.trans (at_nat j q)).symm ▸ o.mem _)).elim
  exact r.symm.trans (at_rest u q)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
