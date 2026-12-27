import LevelRows1794

/-! Separate the supported outcomes of the given name at each finite level, with one relation in the same ground. -/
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
variable {A N : Obj.{u}}

def LevelQuery (C K H T N t J z y : Obj.{u}) :=
  ∃ j ∈ J, ∃ n ∈ omegaCode, z.Equiv (pairSet j n) ∧ AtLevel C K H T N t j n y

theorem CohenBits.level_matrix (c : CohenBits V K omegaCode H k v w)
    (d : Ground V) (hk : K ∈ V) (ho : omegaCode ∈ V) (hc : C ∈ V)
    (hj : J ∈ V) (hd : D ∈ V) (ht : t ∈ V)
    (u : LevelPool V omegaCode K T A N) (he : E ∈ V) :
    ∃ G ∈ V, ∀ z ∈ E, ∀ y ∈ D, (∃ p ∈ C, tag3 z y p ∈ G) ↔ LevelQuery C K H T N t J z y := by
  have hT := u.entries
  have hN := u.inside
  have hh := c.data
  have fm : Binary V (LevelQuery C K H T N t J) := by
    unfold Binary LevelQuery AtLevel Level SingleOn Cell tag3
    ground_formula
  have ex : Compatible (LevelQuery C K H T N t J) := by
    rintro _ _ _ _ ez ey ⟨_,hj',_,hn,r,_,hp,l,m⟩
    exact ⟨_,hj',_,hn,ez.symm.trans r,_,hp,l,(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (.refl _) ey) (.refl _))).mp m⟩
  obtain ⟨_,hf,_,r⟩ := d.relation he hd _ fm ex
  obtain ⟨_,hg,m⟩ := d.product hf hc
  refine ⟨_,hg,fun z hz y hy => ?_⟩
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,ha,_,_,e⟩ := (m _).mp h
    exact (r _ hz _ hy).mp ((PSet.Mem.congr_left (groundPair_inj e).1).mpr ha)
  · rintro h
    have t := (r _ hz _ hy).mpr h
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := h
    exact ⟨_,hp,(m _).mpr ⟨_,t,_,hp,.refl _⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
