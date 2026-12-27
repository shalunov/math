import LevelSizes1794

/-! Count witnesses, not conditions and answers separately. A short prefix of a fixed cover of C times K meets all decisions of a given finite size. -/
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

def MeetsDecision (C R K E F i p : Obj.{u}) :=
  ∃ j ∈ i, ∃ q ∈ C, ∃ y ∈ K, pairSet j (pairSet q y) ∈ E ∧ pairSet q y ∈ F ∧
    ∃ r ∈ C, pairSet r p ∈ R ∧ pairSet r q ∈ R

def LevelCut (C R K O H T N E F n i : Obj.{u}) :=
  ∀ p ∈ C, Level K O H T N n p → (∃ y ∈ K, pairSet p y ∈ F) → MeetsDecision C R K E F i p

theorem CohenBits.level_cut (c : CohenBits V K omegaCode H k v w)
    (s : SingularData V K M) (u : LevelPool V omegaCode K T A N)
    (o : OrderCode C R k)
    (cover : ∀ q ∈ C, ∀ y ∈ K, ∃ j ∈ K, pairSet j (pairSet q y) ∈ E)
    (F : Obj.{u}) (hn : n ∈ omegaCode) :
    ∃ i ∈ K, LevelCut C R K omegaCode H T N E F n i := by
  classical
  obtain ⟨I,_,v',t⟩ := finite_level hn
  let D := {p : Add κ // Level K omegaCode H T N n (k p) ∧ ∃ y ∈ K, pairSet (k p) y ∈ F}
  let f : D → Finset _ := fun p => (add_finite p.val).toFinset
  have m (p : D) : FiniteMap (f p) :=
    fun _ _ _ a b => p.val.functional ((add_finite _).mem_toFinset.mp a)
      ((add_finite _).mem_toFinset.mp b)
  obtain ⟨S,h⟩ := finite_conflicts (Fintype.card I) f m
    (fun p => c.level_size u t _ p.property.1)
  have size (p : D) : ∃ j ∈ K, ∃ y ∈ K, pairSet j (pairSet (k p.val) y) ∈ E ∧
      pairSet (k p.val) y ∈ F := by
    obtain ⟨_,hy,ey⟩ := p.property.2
    obtain ⟨_,hj,e'⟩ := cover _ (o.inside _) _ hy
    exact ⟨_,hj,_,hy,e',ey⟩
  choose a ha b hb e' ey using size
  obtain ⟨i,hi,r⟩ := s.finite_bound S a ha
  refine ⟨_,hi,fun p hp level ans => ?_⟩
  obtain ⟨q,eq⟩ := (o.carrier _).mp hp
  have lv : Level K omegaCode H T N n (k q) := by
    simpa only [Level,Cell,tag3,PSet.Mem.congr_left (pairSet_congr (.refl _) eq)] using level
  have av : ∃ y ∈ K, pairSet (k q) y ∈ F := by
    simpa only [PSet.Mem.congr_left (pairSet_congr eq (.refl _))] using ans
  obtain ⟨z,hz,ag⟩ := h ⟨q,lv,av⟩
  obtain ⟨l,lq,lz⟩ := compatible_of_agree (p := q) (q := z.val) le_rfl
    (fun h₁ h₂ => ag ((add_finite _).mem_toFinset.mpr h₁) ((add_finite _).mem_toFinset.mpr h₂))
  exact ⟨_,r _ hz,_,o.inside _,_,hb z,e' z,ey z,_,o.inside l,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr ((o.order _ _).mpr lq),
    (o.order _ _).mpr lz⟩

end IU1794.Extension.Internal.Ordinary.Total
end
