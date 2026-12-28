import SharpInternalAssignment
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Codes K : V.obj}

/-- Build the actual evaluation-node product, its assignment space, and
the internal rank map on nodes from ranks on formula codes. -/
theorem sharp_evaluation_domain (rk : V.Map K Codes V.omega) :
    ∃ E D Rank,
      (∀ e, V.mem e E ↔ V.Map e V.omega U) ∧ V.Product Codes E D ∧
      V.Map Rank D V.omega ∧
      ∀ c e, V.mem c Codes → V.mem e E →
        V.app Rank (V.ordered c e) = V.app K c := by
  obtain ⟨E,hE⟩ := V.map_space V.omega U
  obtain ⟨D,hD⟩ := V.cartesian Codes E
  let value (p n : V.obj) := ∃ c e, p = V.ordered c e ∧ V.atPair K c n
  obtain ⟨F,hF⟩ := V.relate D V.omega (V.env K)
    (fun s => ∃ c e, s 0 = V.ordered c e ∧ V.atPair (s 2) c (s 1))
    (by int16410)
  change V.Rel D V.omega F value at hF
  have total (p : V.obj) (hp : V.mem p D) :
      ∃ n, V.mem n V.omega ∧ value p n ∧ ∀ m, V.mem m V.omega → value p m → m = n := by
    obtain ⟨c,e,hc,_,rfl⟩ := (hD p).mp hp
    refine ⟨V.app K c,(rk.2 c hc).1,⟨c,e,rfl,(rk.2 c hc).2⟩,?_⟩
    rintro m _ ⟨c',e',ce,r⟩
    obtain ⟨eq,_⟩ := ordered_inj (M := V) ce
    exact (map_at rk (eq.symm ▸ r)).symm
  obtain ⟨map,read⟩ := hF.map total
  refine ⟨E,D,F,hE,hD,map,?_⟩
  intro c e hc he
  obtain ⟨c',e',eq,rel⟩ := read _ ((hD _).mpr ⟨c,e,hc,he,rfl⟩)
  obtain ⟨q,_⟩ := ordered_inj (M := V) eq
  exact (map_at rk (q.symm ▸ rel)).symm

/-- Lift a child formula relation to evaluation nodes with the very same
assignment, as needed for both slots of implication. -/
theorem sharp_lift_child (D F : V.obj) :
    ∃ L, ∀ p q, V.mem p D → V.mem q D →
      (V.atPair L p q ↔ ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair F c c') := by
  obtain ⟨L,hL⟩ := V.relate D D (V.env F)
    (fun s => ∃ c c' e, s 0 = V.ordered c e ∧ s 1 = V.ordered c' e ∧ V.atPair (s 2) c c')
    (by int16410)
  exact ⟨L,hL.2⟩

end IU13B2.Dyadic.InternalTree.Loom
