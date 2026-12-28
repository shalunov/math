import UpperRankLowImage
import RelayExtenderCutoffNative

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H N j a w : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)

private theorem ambient_pair_rank {o : M.obj} {p q : M.obj}
    (v : levels M κ H) (s : M.mem (M.succ o) (M.succ κ))
    (hp : M.mem p (M.app H o)) (hq : M.mem q (M.app H o)) :
    M.mem (M.pair p q) (M.app H (M.succ o)) :=
  (v.2 _ s _).mpr ⟨o,at_top _ _,fun z hz =>
    ((M.laws.pair_spec p q z).mp hz).elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)⟩

include h v

/-- An actual internal finite function whose indices and values are old
elements of V_w is in V_(w+3), even when values are nonordinal. -/
theorem actual_nonordinal_tuple_rank {n z : M.obj}
    (cut : M.mem (supportCutoff w) κ) (dom : M.sub n (M.app H w))
    (zm : M.Map z n (M.app H w)) :
    M.mem z (M.app H (supportCutoff w)) := by
  let w₁ := M.succ w
  let w₂ := M.succ w₁
  have w₂κ : M.mem w₂ κ := h.1.1.1 _ cut _ (at_top _ _)
  have w₁κ : M.mem w₁ κ := h.1.1.1 _ w₂κ _ (at_top _ _)
  refine (v.2 _ (below_top cut) _).mpr ⟨w₂,at_top _ _,?_⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := zm.1 _ ht
  have x := dom _ hi
  have y := (zm.2 _ hi).1
  exact ambient_pair_rank v (below_top w₂κ)
    (ambient_pair_rank v (below_top w₁κ) x x)
    (ambient_pair_rank v (below_top w₁κ) x y)

/-- A single actual model-coded seed table for every internally finite
support domain of the whole higher source V_a. Every tuple of old
nonordinal low-rank values lies in the real image stock and has its
actual derived section, witnessed in the same target. -/
theorem actual_nonordinal_low_seed_table
    (el : Elementary M (M.app H κ) N j) (tn : M.isTrans N)
    (aκ : M.mem a κ) (wa : M.mem w a) (ωw : M.mem M.omega w)
    (fixed : ∀ n, M.mem n M.omega → M.app j n = n)
    (covered : M.sub (M.app H (supportCutoff w)) N) :
    ∃ G C I F, M.Map G M.omega (M.app H κ) ∧
      (∀ n, M.mem n M.omega → ∀ f, M.mem f (M.app G n) ↔ M.Map f n (M.app H a)) ∧
      M.mem C (M.app H κ) ∧ (∀ D, M.mem D C ↔ ∃ n, M.mem n M.omega ∧ D = M.app G n) ∧
      (∀ D, M.mem D C → M.mem (M.power D) (M.app H κ)) ∧
      SeedTable M (M.app H κ) N j C I F ∧
      ∀ n z, M.mem n M.omega → M.Map z n (M.app H w) →
        M.mem z N ∧ M.mem z (M.app j (M.app G n)) ∧
        SeedSection M j (M.app G n) z (M.app F (M.ordered (M.app G n) z)) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have wκ := h.1.1.1 _ aκ _ wa
  have w₁ := inaccessible_succ_mem h wκ
  have w₂ := inaccessible_succ_mem h w₁
  have w₃ := inaccessible_succ_mem h w₂
  have wlt : M.mem w (supportCutoff w) :=
    (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inl (at_top _ _))))
  have inN : M.sub (M.app H w) N := fun u hu =>
    covered _ (v.mono h.1.1 (below_top w₃) wlt _ hu)
  have inside := actual_low_rank_inside_image h v el tn aκ wa inN
  have xr : M.mem (M.app H a) (M.app H κ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨_,aκ,fun _ x => x⟩
  have nR : M.sub M.omega (M.app H κ) :=
    fun n hn => v.ordinals h.1.1 (at_top _ _) _ (h.1.1.1 _ h.2.1 _ hn)
  obtain ⟨K,G,kr,_,m,stock⟩ := actual_rank_distinct_function_stocks h v (rank_omega_mem h v) xr nR
  have g : M.Map G M.omega (M.app H κ) := ⟨m.1,fun i hi =>
    ⟨tr _ (rank_power_mem h v kr) _ (m.2 _ hi).1,(m.2 _ hi).2⟩⟩
  obtain ⟨C,cr,image⟩ := rank_image_closed h v (rank_omega_mem h v) g
  have exactC (D : M.obj) : M.mem D C ↔ ∃ n, M.mem n M.omega ∧ D = M.app G n := by
    constructor
    · intro d
      obtain ⟨n,nn,p⟩ := (image _).mp d
      exact ⟨n,nn,(map_at g p).symm⟩
    · rintro ⟨n,nn,rfl⟩
      exact (image _).mpr ⟨n,nn,(g.2 _ nn).2⟩
  have powers : ∀ D, M.mem D C → M.mem (M.power D) (M.app H κ) :=
    fun D dc => rank_power_mem h v (tr _ cr _ dc)
  obtain ⟨I,F,s⟩ := same_embedding_seed_family el tr powers
  refine ⟨G,C,I,F,g,stock,cr,exactC,powers,s,?_⟩
  intro n z nn zm
  have nw := (ord_mem h.1.1 wκ).1 _ ωw _ nn
  have dom : M.sub n (M.app H w) :=
    fun u un => v.ordinals h.1.1 (below_top wκ) _ ((ord_mem h.1.1 wκ).1 _ nw _ un)
  have zN := covered _ (actual_nonordinal_tuple_rank h v w₃ dom zm)
  have nX := nR _ nn
  have gx := (g.2 _ nn).1
  have iz : M.Map z (M.app j n) (M.app j (M.app H a)) := by
    rw [fixed _ nn]
    exact ⟨zm.1,fun i hi => ⟨inside _ (zm.2 _ hi).1,(zm.2 _ hi).2⟩⟩
  have zs := (elementary_full_function_space el tr tn nX xr gx (stock _ nn) _ zN).mpr iz
  have dC := (exactC _).mpr ⟨n,nn,rfl⟩
  exact ⟨zN,zs,s.2.2 _ _ dC zN zs⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
