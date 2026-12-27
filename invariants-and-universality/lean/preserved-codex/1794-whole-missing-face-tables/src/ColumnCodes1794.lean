import BooleanConclusion1794

/-! Canonical columns and a ground pairing of two tags with each natural index. The cardinal used for the external carrier only parametrizes its points. -/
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

theorem column_enum (K : Obj.{u}) : ∃ (κ : Cardinal.{u+1}) (v : Carrier κ → Obj.{u}),
    Enumeration K v := by
  obtain ⟨r⟩ := Cardinal.eq.mp (mk_ord_toType #(Point K K))
  refine ⟨#(Point K K),fun i => Total.repr (r i),fun x => ?_,fun _ _ e => r.injective ((repr_enum K).inj _ _ e)⟩
  rw [(repr_enum K).all]
  exact ⟨fun ⟨i,e⟩ => ⟨r.symm i,by rw [r.apply_symm_apply];exact e⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩

def digit (b : Bool) : Obj.{u} := tick (if b then 1 else 0)

theorem digit_inj (b c : Bool) (e : (digit.{u} b).Equiv (digit.{u} c)) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (tick_ne 0 1 (by omega) e).elim
  · exact (tick_ne 0 1 (by omega) e.symm).elim
  · rfl

theorem Ground.paired_columns (d : Ground V) (ho : omegaCode ∈ V) :
    ∃ D ∈ V, (∀ x, x ∈ D ↔ ∃ b, x.Equiv (digit.{u} b)) ∧
      ∃ S ∈ V, Cartesian omegaCode D S ∧ SetBijection V omegaCode S := by
  obtain ⟨D,hd,m⟩ := d.finite_graph ho (ULift.{u+1} Bool) (fun i => digit i.down)
    (fun i => d.trans ho (tick_in _))
  have data (x) : x ∈ D ↔ ∃ b, x.Equiv (digit.{u} b) :=
    (m x).trans ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩
  have sub : D ⊆ omegaCode := by
    apply PSet.subset_iff.mpr
    intro x hx
    obtain ⟨_,e⟩ := (data _).mp hx
    exact (PSet.Mem.congr_left e).mpr (tick_in _)
  obtain ⟨S,hs,pr⟩ := d.product ho hd
  have bound := d.square_le ho (d.natural_square ho) ho hd (d.self_le ho)
    (d.inclusion hd ho sub) hs pr
  refine ⟨_,hd,data,_,hs,pr,d.enumerate ho omega_ord (omega_initial V) hs bound ?_⟩
  have hy := (data _).mpr ⟨false,.refl _⟩
  have hv := d.trans hd hy
  apply d.map_bound hs ho (fun z x => z.Equiv (pairSet x (digit false)))
  · unfold Binary;ground_formula
  · exact fun _ _ _ _ ez ex e => ez.symm.trans (e.trans (pairSet_congr ex (.refl _)))
  · exact fun _ _ _ _ _ _ m n => (groundPair_inj (m.symm.trans n)).1
  · exact fun _ h => ⟨_,(pr _).mpr ⟨_,h,_,hy,.refl _⟩,.refl _⟩

end IU1794.Extension.Internal.Ordinary.Total
end
