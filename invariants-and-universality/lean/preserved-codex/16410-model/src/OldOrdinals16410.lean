import CardinalPreservation16410

/-! Any ordinal represented by a ground name is old once cardinalities
are preserved. Its elements are values of subnames in the old double union. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u

theorem ZFCModel.cantor (M : ZFCModel.{u}) (W : M.obj) :
    ¬ M.AtMost (M.power W) W := by
  intro h
  obtain ⟨g,hg,o⟩ := onto_of_small h ⟨M.empty,(M.laws.power_spec _ _).mpr
    (fun z hz => (M.laws.empty_spec z hz).elim)⟩
  obtain ⟨D,hD⟩ := M.cut W (M.env g)
    (fun s => ∃ b, M.atPair (s 1) (s 0) b ∧ ¬ M.mem (s 0) b) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x W ∧ ∃ b, M.atPair g x b ∧ ¬M.mem x b at hD
  obtain ⟨x,hx,e⟩ := o D ((M.laws.power_spec _ _).mpr (fun _ p => ((hD _).mp p).1))
  have no : ¬ M.mem x D := by
    intro p
    obtain ⟨_,b,q,n⟩ := (hD _).mp p
    exact n ((e.symm.trans (map_at hg q)) ▸ p)
  exact no ((hD _).mpr ⟨hx,D,e ▸ (hg.2 _ hx).2,no⟩)

theorem ZFCModel.higher (M : ZFCModel.{u}) (W : M.obj) :
    ∃ d b, M.Card d ∧ M.mem b d ∧ M.AtMost W b := by
  obtain ⟨b,hb,e⟩ := M.laws.choice W
  obtain ⟨a,ha,h⟩ := M.laws.choice (M.power W)
  obtain ⟨d,c,u,_⟩ := initial ha
  rcases ord_compare hb c.1 with s|s
  · exact (M.cantor W (ZFCModel.trans (small_of_equinum h)
      (ZFCModel.trans (small_of_equinum u) (ZFCModel.trans (sub_bound s) (sym_bound e))))).elim
  exact ⟨d,b,c,s,small_of_equinum e⟩

namespace GenericPair
variable (E : GenericPair.{u})

theorem old_ordinal (h : E.cards) (y) (hy : E.extension.Ordinal y) :
    ∃ β, E.ground.Ordinal β ∧ E.includeGround β = y := by
  let M := E.ground
  let N := E.extension
  obtain ⟨τ,d,v,t,tr,hd,hv,e,valn⟩ := E.generated y
  let W := M.sUnion (M.sUnion τ)
  obtain ⟨k,b,c,hb,le⟩ := M.higher W
  have card := (h _).mp c
  rcases ord_compare hy card.1 with sub|mem
  · apply False.elim
    apply smaller card ((E.lift_mem _ _).mpr hb)
    refine ZFCModel.trans (ZFCModel.trans (sub_bound sub) ?_) (E.lift_bound le)
    obtain ⟨R,hR⟩ := N.relate y (E.includeGround W) (N.env v)
      (fun s => N.atPair (s 2) (s 1) (s 0)) (by sets16410)
    change N.Rel y (E.includeGround W) R (fun x z => N.atPair v z x) at hR
    apply disjoint_codes hR
    · intro x hx
      rw [← e] at hx
      obtain ⟨ρ,p,hρ,_,pair,eq⟩ := (valn _ hd x).mp hx
      obtain ⟨w,hw,ew⟩ := (E.membership τ _).mp pair
      have first : N.mem (N.singleton ρ) (E.includeGround w) := by
        rw [ew]
        exact (N.laws.pair_spec _ _ _).mpr (.inl rfl)
      obtain ⟨a,ha,ea⟩ := (E.membership _ _).mp first
      have second : N.mem ρ (E.includeGround a) := by
        rw [ea]
        exact (N.laws.pair_spec _ _ _).mpr (.inl rfl)
      obtain ⟨z,hz,ez⟩ := (E.membership _ _).mp second
      have zw : M.mem z W := (M.laws.union_spec _ _).mpr
        ⟨a,(M.laws.union_spec _ _).mpr ⟨w,hw,ha⟩,hz⟩
      exact ⟨ρ,(E.membership _ _).mpr ⟨z,zw,ez⟩,eq ▸ (hv.2 _ hρ).2⟩
    · intro x z a _ _ _ p q
      exact (map_at hv p).symm.trans (map_at hv q)
  · obtain ⟨a,ha,e⟩ := (E.membership _ _).mp mem
    exact ⟨a,ord_mem c.1 ha,e⟩

end GenericPair
end IU16410
