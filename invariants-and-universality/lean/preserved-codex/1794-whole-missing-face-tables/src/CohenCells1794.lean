import FiniteLevels1794

/-! Code conditions by their actual set of tagged entries in omega times K. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

def Cell (K O H p z : Obj.{u}) :=
  ∃ x ∈ K, ∃ n ∈ O, z.Equiv (pairSet n x) ∧ tag3 x n p ∈ H

def entryCode (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u})
    (t : (Carrier κ × Carrier ℵ₀) × Bool) := pairSet (w (t.1.2,t.2)) (v t.1.1)

theorem CohenBits.entry_inj (c : CohenBits V K O H k v w) {t u}
    (h : (entryCode v w t).Equiv (entryCode v w u)) : t = u := by
  obtain ⟨en,ex⟩ := groundPair_inj h
  obtain ⟨e,b⟩ := Prod.mk.inj (c.columns.inj _ _ en)
  exact Prod.ext (Prod.ext (c.colors.inj _ _ ex) e) b

theorem CohenBits.cells (c : CohenBits V K O H k v w) (p : Add κ) (z : Obj.{u}) :
    Cell K O H (k p) z ↔ ∃ a : p.graph, z.Equiv (entryCode v w a.val) := by
  constructor
  · rintro ⟨_,hx,_,hn,u,h⟩
    obtain ⟨i,ex⟩ := (c.colors.all _).mp hx
    obtain ⟨⟨j,b⟩,en⟩ := (c.columns.all _).mp hn
    exact ⟨⟨_,(c.entry p i j b).mp
      ((PSet.Mem.congr_left (pairSet_congr (pairSet_congr ex en) (.refl _))).mp h)⟩,
      u.trans (pairSet_congr en ex)⟩
  · rintro ⟨⟨⟨⟨i,n⟩,b⟩,h⟩,e⟩
    exact ⟨_,c.colors.inside i,_,c.columns.inside (n,b),e,(c.entry _ _ _ _).mpr h⟩

theorem CohenBits.cell_inj (c : CohenBits V K O H k v w) {p q : Add κ}
    (eq : ∀ z, Cell K O H (k p) z ↔ Cell K O H (k q) z) : p = q := by
  apply graph_ext
  ext t
  have aux (p : Add κ) : Cell K O H (k p) (entryCode v w t) ↔ t ∈ p.graph := by
    rw [c.cells]
    exact ⟨fun ⟨u,e⟩ => c.entry_inj e |>.symm ▸ u.property,fun h => ⟨⟨_,h⟩,.refl _⟩⟩
  exact (aux p).symm.trans ((eq _).trans (aux q))

theorem CohenBits.cell_graph (c : CohenBits V K O H k v w) (d : Ground V)
    (s : SingularData V K M) (ho : O ∈ K) (p : Add κ) :
    ∃ Y ∈ V, (∀ z, z ∈ Y ↔ Cell K O H (k p) z) ∧ ∃ i ∈ K, Box O i Y := by
  classical
  let := (add_finite p).fintype
  obtain ⟨Y,hy,t⟩ := d.finite_graph s.ground p.graph (fun a => entryCode v w a.val)
    (fun a => d.ordered (d.trans (d.trans s.ground ho) (c.columns.inside _))
      (d.trans s.ground (c.colors.inside _)))
  obtain ⟨i,hi,u⟩ := s.finite_bound (Finset.univ : Finset p.graph) (fun a => v a.val.1.1)
    (fun _ => c.colors.inside _)
  refine ⟨_,hy,fun z => (t z).trans (c.cells _ _).symm,_,hi,fun z hz => ?_⟩
  obtain ⟨a,h⟩ := (t _).mp hz
  exact ⟨_,c.columns.inside (a.val.1.2,a.val.2),_,u _ (Finset.mem_univ a),h⟩

end IU1794.Extension.Internal.Ordinary.Total
end
