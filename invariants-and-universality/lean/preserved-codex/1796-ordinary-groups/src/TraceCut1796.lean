import LiteralGroup1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def InternalSet (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u})
    (d : Local M D) (S : Set (Points G d)) :=
  ∃ Z ∈ extension H, Z ⊆ car H D ∧ pull H G d Z = S

theorem trace_cut (l : Linked H m) (p : W.{u} → C.{u}) (hp : Own M (Internal.cut D.carrier p))
    (S : Set (Points G d)) (ok : ∀ (x : Points G d) (w), Own M w → Same G x.raw w →
      (G.holds (p w) ↔ x ∈ S)) : InternalSet H G d S := by
  let V := read H (Internal.cut D.carrier p)
  have sub : V ⊆ car H D := by
    apply PSet.subset_iff.mpr
    intro z hz
    obtain ⟨i,hi,a,e⟩ := (eval_mem _ _ _ _).mp hz
    have h : G.holds (D.carrier.weight i ⊓ p (D.carrier.item i)) := (l.proj _).mpr a
    exact (eval_mem _ _ _ _).mpr ⟨i,hi,(l.proj _).mp (G.inf.mp h).1,e⟩
  refine ⟨V,inside l hp,sub,Set.ext fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨i,hi,a,e⟩ := (eval_mem _ _ _ _).mp hx
    have h : G.holds (D.carrier.weight i ⊓ p (D.carrier.item i)) := (l.proj _).mpr a
    have t := l.cl.item _ d.car i hi
    exact (ok x _ t ((equal l x.owned t).mp e)).mp (G.inf.mp h).2
  · intro hx
    obtain ⟨i,hi,h,e⟩ := l.cl.entry _ d.car _ x.owned G x.full
    have t := l.cl.item _ d.car i hi
    exact (eval_mem _ _ _ _).mpr ⟨i,hi,(l.proj _).mp (G.meet h ((ok x _ t e).mpr hx)),
      (equal l x.owned t).mpr e⟩

theorem open_of_trace (l : Linked H m) (s : Base G d) (r : ReadsOpen G D)
    {S : Set (Points G d)} (u : InternalSet H G d S) :
    letI := s.basis.topology
    IsOpen S → ∃ Z ∈ opens H D, pull H G d Z = S := by
  let _ := s.basis.topology
  obtain ⟨Z,hz,b,e⟩ := u
  intro o
  exact ⟨_,(topology_iff l s r _).mpr ⟨hz,b,e.symm ▸ o⟩,e⟩

theorem subset_of_pull (l : Linked H m) {z w : SetObj.{u}} (hz : z ⊆ car H D)
    (h : pull H G d z ⊆ pull H G d w) : z ⊆ w := by
  apply PSet.subset_iff.mpr
  intro y hy
  obtain ⟨x,e⟩ := (reps l d y).mp (PSet.subset_iff.mp hz hy)
  exact (PSet.Mem.congr_left e).mpr (h ((PSet.Mem.congr_left e).mp hy))

end IU1796.OrdinaryGroups
