import OrdinaryMaps1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

theorem inducing (l : Linked H m) (s : Base G a) (t : Base G d)
    (ra : ReadsOpen G A) (rd : ReadsOpen G D) (sa : Refines H s) (sd : Refines H t)
    {f : Points G a →* Points G d} (k : OpenTraces H f) :
    letI := s.basis.topology
    letI := t.basis.topology
    IsInducing f := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  apply isInducing_iff_nhds.mpr
  intro x
  apply le_antisymm
  · intro U hU
    obtain ⟨V,hv,b⟩ := Filter.mem_comap.mp hU
    obtain ⟨O,o,p,u⟩ := sd (f x) V hv
    obtain ⟨W,w,e⟩ := k.1 O o
    have op := ((topology_iff l s ra W).mp w).2.2
    rw [e] at op
    exact mem_of_superset (op.mem_nhds (show x ∈ f ⁻¹' pull H G d O from p))
      ((Set.preimage_mono u).trans b)
  · intro U hU
    obtain ⟨O,o,p,u⟩ := sa x U hU
    obtain ⟨V,v,e⟩ := k.2 O o
    have op := ((topology_iff l t rd V).mp v).2.2
    have p' : x ∈ pull H G a O := p
    rw [e] at u p'
    exact Filter.mem_comap.mpr ⟨_,op.mem_nhds (show f x ∈ pull H G d V from p'),u⟩

def ActualMap (H : FilterOn M Cube.Condition.{u}) (A D : WTests.{u}) (F : SetObj.{u}) :=
  SetEmbedding (car H A) (opens H A) (read H (multGraph A))
    (car H D) (opens H D) (read H (multGraph D)) F

theorem recover_map (l : Linked H m) (a : Local M A) (d : Local M D)
    (n : Names M A) (p : Names M D) {F : SetObj.{u}} (k : ActualMap H A D F) :
    ∃ f : Points G a →* Points G d, Function.Injective f ∧ Represents H f F := by
  have total (x : Points G a) : ∃ y : Points G d, pairSet (pt H x) (pt H y) ∈ F := by
    obtain ⟨w,hw,g⟩ := (k.1.2 _ ((reps l a).mem x)).1
    obtain ⟨y,e⟩ := (reps l d _).mp hw
    exact ⟨y,(PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mp g⟩
  choose f b using total
  have mul (x y : Points G a) : f (x*y) = f x * f y :=
    unique l d ((mul_at l p (.refl (pt H (f x))) (.refl (pt H (f y))) _).mp
      (k.2.2.1 _ _ _ _ _ _ (prod_at l n x y) (b x) (b y) (b (x*y))))
  have one : f 1 = 1 := by
    apply mul_left_cancel (a := f 1)
    rw [← mul,one_mul,mul_one]
  let g : Points G a →* Points G d := ⟨⟨f,one⟩,mul⟩
  refine ⟨g,?_,fun z => ?_⟩
  · intro x y e
    change f x = f y at e
    have t := b x
    rw [e] at t
    exact unique l a (k.2.1 _ _ _ t (b y))
  · constructor
    · intro hz
      obtain ⟨x,hx,y,hy,e⟩ := k.1.1 _ hz
      obtain ⟨i,eq⟩ := (reps l a _).mp hx
      have w := (PSet.Mem.congr_left (e.trans (pairSet_congr eq (.refl _)))).mp hz
      have u := (k.1.2 _ ((reps l a).mem i)).2 _ hy _ ((reps l d).mem (f i)) w (b i)
      exact ⟨i,e.trans (pairSet_congr eq u)⟩
    · rintro ⟨i,e⟩
      exact (PSet.Mem.congr_left e).mpr (b i)

theorem recover_named (l : Linked H m) (s : Base G a) (t : Base G d)
    (ra : ReadsOpen G A) (rd : ReadsOpen G D) (sa : Refines H s) (sd : Refines H t)
    (n : Names M A) (p : Names M D) (k : ReceivesOrdinary H A D) : Named s t := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  obtain ⟨F,hF,u⟩ := k
  obtain ⟨f,i,e⟩ := recover_map l a d n p u
  have tr := (represents_subspace l e).mp u.2.2.2
  obtain ⟨L,hL,v⟩ := (l.toChart.range l.code l.read l.faithful F).mp hF
  refine ⟨f,⟨inducing l s t ra rd sa sd tr,i⟩,L,hL,fun x y => ?_⟩
  rw [← at_pair l hL,← PSet.Mem.congr_right v]
  constructor
  · intro h
    obtain ⟨z,g,w⟩ := e.point h
    have eq := unique l a g
    subst z
    exact unique l d w.symm
  · rintro rfl
    exact e.at x

end IU1796.OrdinaryGroups
