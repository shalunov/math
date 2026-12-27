import SubsetCodes1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Cantor in the same possibly nonstandard model. -/
theorem no_power_injection (M : ZFCModel.{0}) (A : M.obj) : ¬ M.AtMost (M.power A) A := by
  intro t
  obtain ⟨f,h,s⟩ := onto_of_small t ⟨_,(M.laws.power_spec _ _).mpr (fun _ h =>
    (M.laws.empty_spec _ h).elim : M.sub M.empty A)⟩
  obtain ⟨B,b⟩ := M.cut A (M.env f)
    (fun u => ∃ y, M.atPair (u 1) (u 0) y ∧ ¬ M.mem (u 0) y) (by sets16410)
  change ∀ x, M.mem x B ↔ M.mem x A ∧ ∃ y, M.atPair f x y ∧ ¬ M.mem x y at b
  obtain ⟨x,hx,rfl⟩ := s B ((M.laws.power_spec _ _).mpr (fun _ k => ((b _).mp k).1))
  have n : ¬ M.mem x (M.app f x) := by
    intro a
    obtain ⟨y,r,u⟩ := ((b _).mp a).2
    exact u ((map_at h r) ▸ a)
  exact n ((b _).mpr ⟨hx,_,(h.2 _ hx).2,n⟩)

def ShortOrFull (M : ZFCModel.{0}) :=
  ∀ Y, M.AtMost Y M.K ∨ M.AtMost (M.power M.K) Y

variable (E : CohenExtension.{0})

theorem power_ground_bound (raw : E.relationNames) (pr : E.Preserves) :
    E.extension.AtMost (E.extension.power E.extension.K)
      (E.includeGround (E.ground.power E.ground.K)) := by
  obtain ⟨P,p,b⟩ := E.size
  obtain ⟨C,c⟩ := E.ground.cartesian E.ground.K P
  rw [← pr.K]
  exact ZFCModel.trans (subset_codes E raw _ _ _ p c)
    (E.lift_bound (power_mono (prod_size E.ground.laws.K_spec.1 c
      (E.ground.refl_bound _) (small_of_equinum b))))

/-- Every short internal family has size at most K. The ground names
    contribute only the old successor of K, which is preserved. -/
theorem list_dichotomy (raw : E.relationNames) (pr : E.Preserves) :
    ShortOrFull E.extension := by
  let V := E.ground
  let N := E.extension
  obtain ⟨b,nb,eq⟩ := E.gch _ V.laws.K_spec.1
  have up := ZFCModel.trans (power_ground_bound E raw pr) (E.lift_bound (small_of_equinum eq))
  intro Y
  obtain ⟨a,ha,ya⟩ := N.laws.choice Y
  obtain ⟨d,hd,ad,_⟩ := initial ha
  rcases ord_compare N.laws.K_spec.1.1.1 hd.1 with j|kd
  · exact .inl (ZFCModel.trans (small_of_equinum ya)
      (ZFCModel.trans (small_of_equinum ad) (sub_bound j)))
  · right
    obtain ⟨c,_,rfl⟩ := pr.ordinals d hd.1
    rw [← pr.K] at kd
    have nxt := nb.2.2 c ((pr.card _).mpr hd) ((E.lift_mem _ _).mp kd)
    refine ZFCModel.trans up (ZFCModel.trans (E.lift_bound (sub_bound ?_))
      (ZFCModel.trans (sym_bound ad) (sym_bound ya)))
    exact nxt.elim (fun h => h ▸ (show V.sub b b from fun _ e => e))
      (fun t => ((pr.card _).mpr hd).1.1 _ t)

theorem extension_power_next (raw : E.relationNames) (pr : E.Preserves) :
    ∃ b, E.ground.Next E.ground.K b ∧
      E.extension.Equinum (E.extension.power E.extension.K) (E.includeGround b) := by
  obtain ⟨b,h,e⟩ := E.gch _ E.ground.laws.K_spec.1
  have up := ZFCModel.trans (power_ground_bound E raw pr) (E.lift_bound (small_of_equinum e))
  refine ⟨b,h,antisymm up ?_⟩
  obtain ⟨a,ha,pa⟩ := E.extension.laws.choice (E.extension.power E.extension.K)
  obtain ⟨d,hd,ad,_⟩ := initial ha
  obtain ⟨c,_,rfl⟩ := pr.ordinals d hd.1
  have hc := (pr.card _).mpr hd
  rcases ord_compare E.ground.laws.K_spec.1.1.1 hc.1 with t|t
  · apply False.elim
    apply no_power_injection E.extension E.extension.K
    have l := E.lift_bound (sub_bound t)
    rw [pr.K] at l
    exact ZFCModel.trans (small_of_equinum pa) (ZFCModel.trans (small_of_equinum ad) l)
  refine ZFCModel.trans (E.lift_bound (sub_bound ?_)) (ZFCModel.trans (sym_bound ad) (sym_bound pa))
  rcases h.2.2 _ hc t with rfl|l
  · exact fun _ e => e
  exact hc.1.1 _ l

end IU1796.Lower
