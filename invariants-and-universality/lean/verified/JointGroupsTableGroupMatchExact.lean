module
public import JointGroupsCommutatorFormExact
public import JointGroupsPassivePairingExact
public import JointGroupsDivisibleExtendExact

@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem pairing_lifts_matching_group {G L R D E : Type u}
    [Group G] [AddCommGroup L] [AddCommGroup R] [AddCommGroup D] [AddCommGroup E]
    [DivisibleBy D ℤ] [DivisibleBy E ℤ]
    (hg : ClassTwo G) (d : commutator G →* Multiplicative D)
    (s : Subgroup.center G →* Multiplicative (D × E)) (hs : Function.Injective s)
    (hsd : ∀ x y : G, s (⟨⁅x,y⁆,hg.commutator_in_center (commutatorUnit x y).property⟩) =
      Multiplicative.ofAdd ((d (commutatorUnit x y)).toAdd,0))
    (T : L →+ R →+ D) (l : Additive (CenterQuotient G) →+ L)
    (r : Additive (CenterQuotient G) →+ R) (hl : Function.Injective l)
    (ht : ∀ a b, T (l a) (r b) - T (l b) (r a) = commutatorForm hg d a b) :
    ∃ f : G →* PairingGroup (passiveTensor (E:=E) T), Function.Injective f := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let j := (l.prod r).toMultiplicative.comp q
  let i := PairingGroup.centerEmbedding (passiveTensor (E:=E) T)
  let p := PairingGroup.axes (passiveTensor (E:=E) T)
  have hj : j.ker = Subgroup.center G := by
    ext a
    constructor
    · intro h
      have hh' : j a = 1 := MonoidHom.mem_ker.mp h
      have hh : (l.prod r) (Additive.ofMul (q a)) = (0,0) := hh'
      have hlq : l (Additive.ofMul (q a)) = 0 := congrArg Prod.fst hh
      exact (QuotientGroup.eq_one_iff a).mp (hl (hlq.trans (map_zero l).symm))
    · intro h
      apply MonoidHom.mem_ker.mpr
      change (l.prod r) (Additive.ofMul (q a)) = 0
      rw [show Additive.ofMul (q a) = 0 from (QuotientGroup.eq_one_iff a).mpr h,map_zero]
  have hcompat (a b : G) (x y : PairingGroup (passiveTensor (E:=E) T))
      (hx : j a = p x) (hy : j b = p y) :
      ∃ z : Subgroup.center G, (z : G) = ⁅a,b⁆ ∧ i (s z) = ⁅x,y⁆ := by
    let aa := Additive.ofMul (q a)
    let bb := Additive.ofMul (q b)
    have hx₁ : l aa = x.left := congrArg (fun p : Multiplicative (L × R) => p.toAdd.1) hx
    have hx₂ : r aa = x.right := congrArg (fun p : Multiplicative (L × R) => p.toAdd.2) hx
    have hy₁ : l bb = y.left := congrArg (fun p : Multiplicative (L × R) => p.toAdd.1) hy
    have hy₂ : r bb = y.right := congrArg (fun p : Multiplicative (L × R) => p.toAdd.2) hy
    refine ⟨⟨⁅a,b⁆,hg.commutator_in_center (commutatorUnit a b).property⟩,rfl,?_⟩
    rw [hsd,PairingGroup.commutator_coordinates]
    refine PairingGroup.extensionality ?_ ?_ ?_
    · rfl
    · rfl
    change (((d (commutatorUnit a b)).toAdd,0) : D × E) =
      (T x.left y.right,0) - (T y.left x.right,0)
    rw [← hx₁,← hx₂,← hy₁,← hy₂]
    apply Prod.ext
    · change (d (commutatorUnit a b)).toAdd = T (l aa) (r bb) - T (l bb) (r aa)
      rw [ht]
      exact (commutatorForm_on hg d a b).symm
    · exact (sub_zero (0 : E)).symm
  let : DivisibleBy (Additive (Multiplicative (D × E))) ℤ := by
    change DivisibleBy (D × E) ℤ
    infer_instance
  obtain ⟨f,hf,_,_⟩ := lift_by_central_correction s hs i PairingGroup.centerEmbedding_injective
    (PairingGroup.centerEmbedding_central _) p (PairingGroup.axes_surjective _) (PairingGroup.axes_ker _)
    j hj hcompat (canRetractAbelian_of_divisible (Multiplicative (D × E)))
  exact ⟨f,hf⟩

#print axioms pairing_lifts_matching_group
end
end IU.Root.Ch17.JointGroups
