import SetGeneric1794

/-! Ground order and generic set in the other direction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

abbrev GenericSet (M : Hull.{u}) (P : Type u) [Preorder P] :=
  SetGeneric (base M) (axisSet M P) (orderSet M P)
abbrev U (M : Hull.{u}) (P : Type u) (g : SetObj.{u}) :=
  byNames (base M) (axisSet M P) g

theorem present_filter (e : Presentation P B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, Evaluation e H κ θ →
      orderSet M P ∈ base M ∧ ∃ g ∈ extension H, GenericSet M P g ∧ Tracks H g := by
  filter_upwards [order_trace (P := P),separates (P := P),
    diagonalS fun s : {s : P × P // s.1 ≤ s.2} => (has s.val.1).and (has s.val.2)]
    with M o i h H t
  obtain ⟨G,m,l⟩ := t.witness
  obtain ⟨_,hr,_,hr',⟨g,hg,hg'⟩,meet⟩ := t.ground
  have eq : (orderSet M P).Equiv (old M (orderCode P)) := by
    apply PSet.Mem.ext
    intro z
    constructor
    · intro hz
      obtain ⟨s,es⟩ := PSet.mem_def.mp hz
      exact (PSet.Mem.congr_left es).mpr
        ((hr' _ s.down.val.1.property _ s.down.val.2.property).mpr s.down.property)
    · intro hz
      obtain ⟨s,hs,es⟩ := (old_mem _ _).mp hz
      obtain ⟨hp,hq⟩ := h s hs
      have ep := l.toChart.oldPair (l.code.label _ hp) (l.code.label _ hq)
      exact (PSet.Mem.congr_left (es.trans ep)).mpr ((o _ hp _ hq).mpr s.property)
  have tr : Tracks H g := by
    intro p hp
    rw [hg']
    constructor
    · rintro ⟨q,hq,ep⟩
      exact (i _ hp _ (H.inside _ hq) ep).symm ▸ hq
    · intro h'
      exact ⟨_,h',.refl _⟩
  obtain ⟨p,hp⟩ := H.nonempty
  refine ⟨
    ((PSet.Mem.congr_left eq).mpr hr),g,hg,
    ⟨?_,⟨_,(tr p (H.inside _ hp)).mpr hp⟩,?_,?_,?_⟩,tr⟩
  · apply PSet.subset_iff.mpr
    intro x hx
    obtain ⟨q,hq,ex⟩ := (hg' x).mp hx
    exact (axis_mem P _).mpr ⟨_,H.inside _ hq,ex⟩
  · intro x hx y hy he
    obtain ⟨q,hq,ex⟩ := (hg' x).mp hx
    obtain ⟨r,hr,ey⟩ := (axis_mem P _).mp hy
    have le := (o _ (H.inside _ hq) _ hr).mp ((PSet.Mem.congr_left (pairSet_congr ex ey)).mp he)
    exact (hg' _).mpr ⟨_,H.upward _ hq _ hr le,ey⟩
  · intro x hx y hy
    obtain ⟨q,hq,ex⟩ := (hg' x).mp hx
    obtain ⟨r,hr,ey⟩ := (hg' y).mp hy
    obtain ⟨s,hs,sq,sr⟩ := H.directed _ hq _ hr
    have he := H.inside _ hs
    exact ⟨_,(tr _ he).mpr hs,
      (PSet.Mem.congr_left (pairSet_congr (.refl _) ex)).mpr ((o _ he _ (H.inside _ hq)).mpr sq),
      (PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mpr ((o _ he _ (H.inside _ hr)).mpr sr)⟩
  · intro D hd _ hm
    obtain ⟨q,hq,hq'⟩ := meet _ hd (by
      simpa only [PSet.Mem.congr_right eq] using! hm)
    exact ⟨_,(tr _ (H.inside _ hq)).mpr hq,hq'⟩

end IU1794.Extension.Internal.Ordinary
end
