import CohenConditions16410

/-! Exact size and the splitting dense sets for the internal forcing. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u

theorem ZFCModel.poset_size (M : ZFCModel.{u}) (cp : M.CountablePower M.K) :
    ∃ P, (∀ p, M.mem p P ↔ M.AddCondition p) ∧ M.Equinum P M.K := by
  obtain ⟨P,hP⟩ := M.poset
  have z := M.laws.infinity.1.1
  have z1 : M.mem M.empty M.one := (M.mem_succ _ _).mpr (.inr rfl)
  have z2 : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl z1)
  have hk := M.laws.K_spec.1
  refine ⟨P,hP,antisymm ?_ ?_⟩
  · obtain ⟨A,hA⟩ := M.cartesian M.K M.K
    have sq := square hk hA
    have ωk := sub_bound (hk.1.1.1 _ (omega_lt_K M))
    have two := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ z)
    have twoK := ZFCModel.trans (sub_bound (M.omega_ord.1 _ two)) ωk
    obtain ⟨C,hC⟩ := M.cartesian M.K M.omega
    obtain ⟨B,hB⟩ := M.cartesian C M.two
    have small := ZFCModel.trans (product_bound hC hA (M.refl_bound M.K) ωk) sq
    apply countable_family hk cp (ZFCModel.trans (product_bound hB hA small twoK) sq)
    intro p hp
    obtain ⟨⟨n,hn,e⟩,shape,_⟩ := (hP p).mp hp
    refine ⟨?_,ZFCModel.trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ hn))⟩
    intro x hx
    obtain ⟨i,m,b,hi,hm,hb,t⟩ := shape x hx
    exact (hB _).mpr ⟨_,_,(hC _).mpr ⟨i,m,hi,hm,rfl⟩,hb,t⟩
  · obtain ⟨r,hr⟩ := M.relate M.K P (M.env M.empty)
      (fun s => ∃ y z, y = M.ordered (s 0) (s 2) ∧ z = M.ordered y (s 2) ∧
        (∀ t, M.mem t (s 1) ↔ t = z)) (by sets16410)
    change M.Rel M.K P r (fun i p => ∃ y z, y = M.ordered i M.empty ∧ z = M.ordered y M.empty ∧
      ∀ t, M.mem t p ↔ t = z) at hr
    apply disjoint_codes hr
    · intro i hi
      have h := extend_condition (empty_condition M) hi z z2 (fun _ => M.laws.empty_spec _)
      refine ⟨_,(hP _).mpr h,_,_,rfl,rfl,?_⟩
      intro t
      exact (M.adjoin_iff _ _ _).trans ⟨fun p => p.elim
        (fun u => (M.laws.empty_spec _ u).elim) id,Or.inr⟩
    · rintro i j p _ _ _ ⟨_,_,rfl,rfl,a⟩ ⟨_,_,rfl,rfl,b⟩
      exact (ordered_inj (M := M) (ordered_inj (M := M) ((b _).mp ((a _).mpr rfl))).1).1

theorem GenericPair.build_splits (E : GenericPair.{u}) : E.Splits := by
  let M := E.ground
  obtain ⟨P,hP⟩ := M.poset
  intro i j hi hj ne
  obtain ⟨D,hD⟩ := M.cut P (push M.omega (push i (push j (push M.one (M.env M.empty)))))
    (fun s => ∃ n u v, M.mem n (s 1) ∧ u = M.ordered (s 2) n ∧ v = M.ordered (s 3) n ∧
      M.atPair (s 0) u (s 4) ∧ M.atPair (s 0) v (s 5)) (by sets16410)
  change ∀ p, M.mem p D ↔ M.mem p P ∧ ∃ n u v, M.mem n M.omega ∧ u = M.ordered i n ∧
    v = M.ordered j n ∧ M.atPair p u M.one ∧ M.atPair p v M.empty at hD
  refine ⟨D,⟨fun p h => (hP _).mp ((hD p).mp h).1,?_⟩,?_⟩
  · intro p hp
    obtain ⟨n,hn,free⟩ := free_row hp
    have one : M.mem M.one M.two := (M.mem_succ _ _).mpr (.inr rfl)
    have zero : M.mem M.empty M.two :=
      (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
    have a := extend_condition hp hi hn one (free i)
    have b := extend_condition a hj hn zero fun c t =>
      (put_bit.mp t).elim (free j c) fun h => ne h.1.symm
    refine ⟨_,(hD _).mpr ⟨(hP _).mpr b,n,_,_,hn,rfl,rfl,?_,?_⟩,?_⟩
    · exact put_bit.mpr (.inl (put_bit.mpr (.inr ⟨rfl,rfl,rfl⟩)))
    · exact put_bit.mpr (.inr ⟨rfl,rfl,rfl⟩)
    · exact fun _ h => (M.adjoin_iff _ _ _).mpr (.inl ((M.adjoin_iff _ _ _).mpr (.inl h)))
  · intro p hp
    obtain ⟨_,n,_,_,hn,rfl,rfl,a,b⟩ := (hD p).mp hp
    exact ⟨n,hn,a,b⟩

end IU16410
