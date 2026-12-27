import IUOrdinaryValuation1794

/-! Valuation using only sets. No Hull, presentation, Boolean algebra,
or generic quotient occurs in the definitions evalAt, IsName, or byNames. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def evalAt (C g : SetObj.{u}) : SetObj.{u} → SetObj.{u} :=
  PSet.mem_wf.transGen.fix (C := fun _ => SetObj.{u}) fun a rec =>
    .mk {s : Slots C.Func a // C.Func s.cond ∈ g} fun s => rec _ s.val.lt

def IsName (C a : SetObj.{u}) :=
  ∃ S : Set SetObj.{u}, (∃ b ∈ S, a.Equiv b) ∧
    ∀ b ∈ S, ∀ z ∈ b, ∃ c ∈ S, ∃ p ∈ C, z.Equiv (pairSet c p)

def byNames (V C g : SetObj.{u}) : SetObj.{u} :=
  .mk {a : V.Type // IsName C (V.Func a)} fun a => evalAt C g (V.Func a.val)

theorem evalAt_mem (C g a z : SetObj.{u}) :
    z ∈ evalAt C g a ↔ ∃ s : Slots C.Func a, C.Func s.cond ∈ g ∧
      z.Equiv (evalAt C g s.child) := by
  rw [show evalAt C g a = PSet.mk {s : Slots C.Func a // C.Func s.cond ∈ g}
    (fun s => evalAt C g s.val.child) from WellFounded.fix_eq _ _ _,PSet.mem_def]
  exact ⟨fun ⟨s,e⟩ => ⟨_,s.property,e⟩,fun ⟨s,h,e⟩ => ⟨⟨_,h⟩,e⟩⟩

omit [Preorder P] in
theorem isName (a : SetObj.{u}) : IsName (axisSet M P) a ↔ Hereditary M P a := by
  constructor
  · rintro ⟨S,hs,h⟩
    refine ⟨S,hs,fun b hb z hz => ?_⟩
    obtain ⟨c,hc,q,hq,ez⟩ := h b hb z hz
    obtain ⟨p,hp,eq⟩ := (axis_mem P _).mp hq
    exact ⟨_,hc,_,hp,ez.trans (pairSet_congr (.refl _) eq)⟩
  · rintro ⟨S,hs,h⟩
    refine ⟨S,hs,fun b hb z hz => ?_⟩
    obtain ⟨c,hc,p,hp,ez⟩ := h b hb z hz
    exact ⟨_,hc,_,(axis_mem P _).mpr ⟨_,hp,.refl _⟩,ez⟩

variable {H : FilterOn M P} {g : SetObj.{u}}
def Tracks (H : FilterOn M P) (g : SetObj.{u}) :=
  ∀ p : P, Has M p → (key M p ∈ g ↔ p ∈ H.carrier)

theorem agree (t : Tracks H g) (a : SetObj.{u}) :
    (evalAt (axisSet M P) g a).Equiv (val H a) := by
  induction a using PSet.mem_wf.transGen.induction with
  | h a ih =>
    apply PSet.Mem.ext
    intro z
    rw [evalAt_mem,val_mem]
    constructor
    · rintro ⟨s,hs,ez⟩
      let p : ULift.{u+1} {p : P // Has M p} := s.cond
      exact ⟨s.child,p.down.val,s.entry,(t _ p.down.property).mp hs,
        ez.trans (ih _ s.lt)⟩
    · rintro ⟨b,p,hb,hp,ez⟩
      let i : (axisSet M P).Type := ⟨⟨p,H.inside _ hp⟩⟩
      have he : groundPair b ((axisSet M P).Func i) ∈ a := hb
      obtain ⟨s,hs,es⟩ := Slots.select he
      refine ⟨s,?_,(ez.trans (val_congr H es)).trans (ih _ s.lt).symm⟩
      rw [hs]
      exact (t p (H.inside _ hp)).mpr hp

theorem byNames_eq (t : Tracks H g) :
    (byNames (base M) (axisSet M P) g).Equiv (extension H) := by
  apply PSet.Mem.ext
  intro z
  rw [byNames,extension,PSet.mem_def,PSet.mem_def]
  constructor
  · rintro ⟨i,ez⟩
    let b : {b : PSet.{u} // Own M b} := i.val
    exact ⟨⟨_,b.property,(isName _).mp i.property⟩,ez.trans (agree t (old M b.val))⟩
  · rintro ⟨a,ez⟩
    exact ⟨⟨⟨a.val,a.property.1⟩,(isName _).mpr a.property.2⟩,ez.trans (agree t _).symm⟩

end IU1794.Extension.Internal.Ordinary
end
