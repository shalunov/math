import IU1772ElementaryAssignments
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def basis (N O U A H : ZFSet.{u}) :=
  insert (pairOp U) (insert (addOp N U) (insert (shiftOp N O U A) (insert H (∅ : ZFSet.{u}))))

theorem digits_sub (W : Space N) (h : Arithmetic N n t) (o : Digits O) : O ⊆ n := by
  obtain ⟨D,d,i,k⟩ := h.room
  have high : High n n := fun _ p => larger W (W.down h.idx.1 d) d k h.idx.1 h.reg p
  intro x m
  obtain ⟨j,rfl⟩ := (o.2 _).mp m
  exact digit_in h.reg.1.1 high d j

theorem basis_small (W : Space N) (h : Arithmetic N n t) (um : U ∈ N)
    (om : O ∈ N) (o : Digits O) (env : Envs N O U A)
    (hm : H ∈ N) (one : Single H) :
    basis N O U A H ∈ N ∧ (∀ r ∈ basis N O U A H, Single r) ∧ Below N (basis N O U A H) n := by
  obtain ⟨p,b⟩ := pair_op W um
  obtain ⟨q,c⟩ := add_op W um
  obtain ⟨s,d⟩ := shift_op W um om o env
  have os := digits_sub W h o
  have ins {a x} (k : Reach.Bunch N n N a) (m : x ∈ N) :=
    Reach.bunch_step W om o h.idx os k m m
  have m : Reach.Bunch N n N (basis N O U A H) :=
    ins (ins (ins (ins (Reach.bunch_zero W om o) hm) s) q) p
  refine ⟨m.1,?_,m.2.2⟩
  intro r l
  rcases mem_insert_iff.mp l with rfl|l
  · exact b
  rcases mem_insert_iff.mp l with rfl|l
  · exact c
  rcases mem_insert_iff.mp l with rfl|l
  · exact d
  rcases mem_insert_iff.mp l with rfl|l
  · exact one
  exact (notMem_empty _ l).elim

theorem env_sub (W : Space N) (h : Arithmetic N n t) (o : Digits O)
    (st : Stable N χ) (tc : t ∈ χ) (env : Envs N O (sectionH N χ) A) :
    A ⊆ sectionH N χ := by
  have nc := st.1.1.1.1 _ tc _ h.nt
  have oc : O ∈ χ := by
    by_cases eq : O = n
    · exact eq.symm ▸ nc
    exact st.1.1.1.1 _ nc _ (ord_cut o.1 h.reg.1.1 (digits_sub W h o) eq)
  intro v l
  obtain ⟨m,f⟩ := (env.2 v).mp l
  exact st.2.2.2.2.2 O oc v m f

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
