import IU13BNativeOmegaTrackUnion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- Real internal Replacement/Separation joins strictly cofinal,
successively compatible arbitrary-ordinal map prefixes. -/
theorem native_omega_maps_union {g G d κ : M.obj} (gm : M.Map g M.omega G)
    (dm : M.Map d M.omega M.omega)
    (good : ∀ n, M.mem n M.omega → M.Map (M.app g n) (M.app d n) κ)
    (step : ∀ n, M.mem n M.omega → M.sub (M.app g n) (M.app g (M.succ n)))
    (inc : ∀ n, M.mem n M.omega → M.mem (M.app d n) (M.app d (M.succ n))) :
    ∃ f, M.Map f M.omega κ ∧ ∀ n, M.mem n M.omega → M.sub (M.app g n) f := by
  obtain ⟨f,r⟩ := M.relate M.omega κ (push g (M.env M.omega))
    (fun s => ∃ n v, M.mem n (s 3) ∧ M.atPair (s 2) n v ∧ M.atPair v (s 0) (s 1))
    (by sets16410)
  change M.Rel M.omega κ f
    (fun i a => ∃ n v, M.mem n M.omega ∧ M.atPair g n v ∧ M.atPair v i a) at r
  have ex (i : M.obj) (iw : M.mem i M.omega) :
      ∃ a, M.mem a κ ∧ (∃ n v, M.mem n M.omega ∧ M.atPair g n v ∧ M.atPair v i a) ∧
        ∀ b, M.mem b κ → (∃ n v, M.mem n M.omega ∧ M.atPair g n v ∧ M.atPair v i b) → b = a := by
    obtain ⟨n,nw,in'⟩ := native_omega_strict_cofinal dm inc i iw
    have gr := (good _ nw).2 _ in'
    refine ⟨_,gr.1,⟨n,_,nw,(gm.2 _ nw).2,gr.2⟩,?_⟩
    rintro b _ ⟨m,v,mw,mv,vb⟩
    rw [←map_at gm mv] at vb
    rcases M.omega_ord.2.2 _ _ nw mw with rfl|nm|mn
    · exact (map_at (good _ nw) vb).symm
    · have x := native_omega_nested gm step _ _ mw nm _ gr.2
      exact (map_at (good _ mw) vb).symm.trans (map_at (good _ mw) x)
    · exact (map_at (good _ nw) (native_omega_nested gm step _ _ nw mn _ vb)).symm
  obtain ⟨fm,_⟩ := r.map ex
  refine ⟨f,fm,?_⟩
  intro n nw u hu
  obtain ⟨i,ia,rfl⟩ := (good _ nw).1 _ hu
  have iw := M.omega_ord.1 _ (dm.2 _ nw).1 _ ia
  have aw := (pair_domain (good _ nw) hu).2
  exact (r.2 _ _ iw aw).mpr ⟨n,_,nw,(gm.2 _ nw).2,hu⟩

end IU13B1.NativeProjection

