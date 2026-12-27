import CoordinatePowers1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R f g w T U p P a Z τ σ d i j L x : M.obj}

theorem moment_zero (e : Exponent M Q R T U p f P) (r : Records M Q R f g w P a Z)
    (s : Restricted D M.K Z) (m : MomentRows D R Z P L) (hx : M.mem x D.carrier)
    (h : M.mem (recordAt G σ d) Z) :
    M.app (M.app L x) (recordAt G σ d) = Q ↔ M.app x (recordAt G σ d) = G.id := by
  have n := (r.read G).mp h
  have k := n.2.1.norm
  have v := ((s.sections _).mp hx).2.1 G _ h
  rw [m.read _ hx G σ d h]
  constructor
  · exact fun t => n.2.2.1 _ v (e.nonzero (k.norm.2 _ v).1 t)
  · intro z
    rw [z,k.zero,e.zero]

def SupportOf (M : ZFCModel.{0}) (Z Q b Y : M.obj) :=
  ∀ i, M.mem i Y ↔ M.mem i Z ∧ M.app b i ≠ Q

theorem moment_support (e : Exponent M Q R T U p f P) (r : Records M Q R f g w P a Z)
    (s : Restricted D M.K Z) (m : MomentRows D R Z P L) (hx : M.mem x D.carrier) :
    ∃ Y, SupportOf M Z Q (M.app L x) Y ∧ FiniteSet M Y ∧ (Y = M.empty ↔ x = D.id) := by
  have y := m.map D hx
  obtain ⟨Y,o⟩ := M.cut Z (push (M.app L x) (M.env Q))
    (fun b => ¬M.atPair (b 1) (b 0) (b 2)) (by sets16410)
  have t : SupportOf M Z Q (M.app L x) Y := by
    intro i
    refine (o _).trans (and_congr_right (fun hi => ?_))
    exact ⟨fun j k => j (k ▸ (y.2 _ hi).2),fun j k => j (map_at y k)⟩
  obtain ⟨_,_,B,b,h⟩ := (s.sections _).mp hx
  refine ⟨Y,t,finite_sub ?_ b,?_,?_⟩
  · intro i hi
    obtain ⟨k,n⟩ := (t _).mp hi
    obtain ⟨G,σ,d,rfl,_⟩ := (r _).mp k
    exact Classical.byContradiction (fun bad => n ((moment_zero D G e r s m hx k).mpr
      (h _ _ k bad)))
  · intro z
    apply r.same_values D s hx D.unit_mem
    intro J ρ d v _
    refine ((moment_zero D J e r s m hx v).mp ?_).trans (s.neutral J _ v).symm
    exact Classical.byContradiction (fun no => M.laws.empty_spec _ (z ▸ (t _).mpr ⟨v,no⟩))
  · rintro rfl
    apply M.laws.ext
    intro i
    refine ⟨?_,fun u => (M.laws.empty_spec _ u).elim⟩
    intro u
    obtain ⟨h',no⟩ := (t _).mp u
    obtain ⟨G,σ,d,rfl,_⟩ := (r _).mp h'
    exact (no ((moment_zero D G e r s m D.unit_mem h').mpr (s.neutral G _ h'))).elim

end IU1796.History
