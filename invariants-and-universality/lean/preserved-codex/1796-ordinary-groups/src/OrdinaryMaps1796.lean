import InducedOpens1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

variable {f : Points G a →* Points G d} {F V W : SetObj.{u}}

def Represents (H : FilterOn M Cube.Condition.{u}) (f : Points G a →* Points G d)
    (F : SetObj.{u}) :=
  Edges F (fun x : Points G a => pt H x) (fun x => pt H (f x))

theorem Represents.point (e : Represents H f F) {x y : SetObj.{u}} (h : pairSet x y ∈ F) :
    ∃ i, x.Equiv (pt H i) ∧ y.Equiv (pt H (f i)) := by
  obtain ⟨i,p⟩ := (e _).mp h
  exact ⟨i,groundPair_inj p⟩

theorem Represents.at (e : Represents H f F) (x : Points G a) :
    pairSet (pt H x) (pt H (f x)) ∈ F :=
  (e _).mpr ⟨x,.refl _⟩

theorem Represents.match_iff (l : Linked H m) (e : Represents H f F) :
    Matches (car H A) F V W ↔ pull H G a V = f ⁻¹' pull H G d W := by
  constructor
  · intro g
    exact Set.ext fun x => g _ ((reps l a).mem x) _ (e.at x)
  · intro g x _ y h
    obtain ⟨i,r,t⟩ := e.point h
    rw [PSet.Mem.congr_left r,PSet.Mem.congr_left t]
    exact Set.ext_iff.mp g i

theorem represents_subspace (l : Linked H m) (e : Represents H f F) :
    Subspace (car H A) (opens H A) (opens H D) F ↔ OpenTraces H f := by
  unfold Subspace OpenTraces
  simp only [e.match_iff l]

theorem transfer_map (l : Linked H m) (n : Names M A) (p : Names M D)
    (e : Represents H f F) (h : Function.Injective f) (r : OpenTraces H f) :
    SetEmbedding (car H A) (opens H A) (read H (multGraph A))
      (car H D) (opens H D) (read H (multGraph D)) F := by
  refine ⟨Edges.function e (reps l a) (unique l a) (fun i => (reps l d).mem (f i)),?_,?_,
    (represents_subspace l e).mpr r⟩
  · intro x y z u v
    obtain ⟨i,xi,zi⟩ := e.point u
    obtain ⟨j,yj,zj⟩ := e.point v
    have eq := h (unique l d (zi.symm.trans zj))
    subst j
    exact xi.trans yj.symm
  · intro x y z x' y' z' xy g b c
    obtain ⟨i,xi,u⟩ := e.point g
    obtain ⟨j,yj,v⟩ := e.point b
    obtain ⟨k,zk,w⟩ := e.point c
    have eq := unique l a (zk.symm.trans ((mul_at l n xi yj z).mp xy))
    rw [mul_at l p u v,← map_mul,← eq]
    exact w

def ReceivesOrdinary (H : FilterOn M Cube.Condition.{u}) (A D : WTests.{u}) :=
  ∃ F ∈ extension H, SetEmbedding (car H A) (opens H A) (read H (multGraph A))
    (car H D) (opens H D) (read H (multGraph D)) F

theorem transfer_named (l : Linked H m) (s : Base G a) (t : Base G d)
    (ra : ReadsOpen G A) (rd : ReadsOpen G D) (k : Relations G) (w : Supported M)
    (n : Names M A) (p : Names M D) (ha : Own M A) (hd : Own M D)
    (u : Interiors G) (z : Named s t) :
    ∃ (f : Points G a →* Points G d) (F : SectionHost.W.{u}), Own M F ∧
      Represents H f (read H F) ∧ MapsIn H A.carrier D.carrier F ∧
      SetEmbedding (car H A) (opens H A) (read H (multGraph A))
        (car H D) (opens H D) (read H (multGraph D)) (read H F) := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  obtain ⟨j,hj,L,o,c⟩ := z
  have g : Codes j L := ⟨o,c⟩
  have h := w A ha D hd L o
  have e : Represents H j (read H (trimmed A D L)) := trim_edges l g h
  exact ⟨j,_,h,e,map_fun l h (f := j) e,
    transfer_map l n p e hj.injective (open_traces l s t ra rd k hd u g hj)⟩

end IU1796.OrdinaryGroups
