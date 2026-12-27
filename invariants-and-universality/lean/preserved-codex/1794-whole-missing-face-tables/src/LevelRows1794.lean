import CountableGrid1794

/-! At a fixed finite size a single ordinal decision has only finitely many pairwise incompatible outcomes. -/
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
variable {A N n : Obj.{u}}

def AtLevel (C K H T N t j n y : Obj.{u}) :=
  ∃ p ∈ C, Level K omegaCode H T N n p ∧ tag3 j y p ∈ t

theorem CohenBits.finite_row (c : CohenBits V K omegaCode H k v w)
    (u : LevelPool V omegaCode K T A N) (o : OrderCode C R k)
    (h : Decision J D g t f k) (hj : j ∈ J) (hn : n ∈ omegaCode)
    (m : ∀ y ∈ Y, y ∈ D ∧ AtLevel C K H T N t j n y) :
    ¬SetAtMost V omegaCode Y := by
  classical
  obtain ⟨I,_,v',r⟩ := finite_level hn
  let U := {a : Add κ // Level K omegaCode H T N n (k a) ∧
    ∃ y ∈ D, tag3 j y (k a) ∈ t}
  choose val vh ve using fun p : U => p.property.2
  let b := fun p : U => (add_finite p.val).toFinset
  have s (p : U) : FiniteMap (b p) :=
    fun _ _ _ a b => p.val.functional ((add_finite _).mem_toFinset.mp a)
      ((add_finite _).mem_toFinset.mp b)
  obtain ⟨S,a⟩ := finite_conflicts (Fintype.card I) b s
    (fun (p : U) => c.level_size u r p.val p.property.1)
  apply omega_initial_aux (V := V) (fun p : ↥S => val p.val)
  intro y hy
  obtain ⟨hd,_,hp,l,e⟩ := m _ hy
  obtain ⟨q,eq⟩ := (o.carrier _).mp hp
  have lv : Level K omegaCode H T N n (k q) := by
    simpa only [Level,Cell,tag3,PSet.Mem.congr_left (pairSet_congr (.refl _) eq)] using l
  have e' := (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp e
  obtain ⟨p,hp,ag⟩ := a ⟨q,lv,_,hd,e'⟩
  obtain ⟨z,zq,zp⟩ := compatible_of_agree (p := q) (q := p.val) le_rfl
    (fun h₁ h₂ => ag ((add_finite _).mem_toFinset.mpr h₁) ((add_finite _).mem_toFinset.mpr h₂))
  exact ⟨⟨_,hp⟩,h.unique _ hj z _ hd _ (vh p) (h.down _ hj _ hd _ _ zq e')
    (h.down _ hj _ (vh p) _ _ zp (ve p))⟩

end IU1794.Extension.Internal.Ordinary.Total
end
