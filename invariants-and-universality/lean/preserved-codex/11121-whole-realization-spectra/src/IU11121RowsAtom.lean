import IU11121RowsGraphEvent
import IU11121RowsUniversalNull
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem graph_section (mh : V.Map h i y)
    (read : ∀ x z, V.mem x i → V.mem z y → (V.atPair a x z ↔ V.app h x = z))
    (mx : V.mem x i) : SectionAt V.toSets y a x (V.singleton (V.app h x)) := by
  intro z
  rw [singleton_iff V.laws]
  constructor
  · rintro rfl
    exact ⟨(mh.2 _ mx).1,(read _ _ mx (mh.2 _ mx).1).mpr rfl⟩
  exact fun hz => ((read _ _ mx hz.1).mp hz.2).symm

theorem graph_atom_locus (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (prod : Product V.toSets i b y c w e) (ker : Kernel V.toSets i b y c Q)
    (mh : Meas V.toSets i b y c h) :
    ∃ a A, V.mem a e ∧ (∀ x z, V.mem x i → V.mem z y → (V.atPair a x z ↔ V.app h x = z)) ∧
      V.mem A b ∧ ∀ x, V.mem x A ↔ V.mem x i ∧ V.app (V.app Q x) (V.singleton (V.app h x)) ≠ V.empty := by
  obtain ⟨a,ma,read⟩ := borel_graph law.1.1 std prod mh
  obtain ⟨s,sam⟩ := kernel_sampler law.1 law.2.1 std ker
  obtain ⟨v,g,t,mv,_,_,_,sections,_⟩ := sampler_events law.1.2.1.1 std.2.1 prod sam ma
  obtain ⟨A,mA,ev⟩ := positive_sections law mv
  refine ⟨_,_,ma,read,mA,fun x => (ev x).trans (and_congr_right fun mx => ?_)⟩
  obtain ⟨ga,tv,eq⟩ := sections x mx
  rw [section_eq ga (graph_section mh.1 read mx)] at eq
  rw [← eq]
  exact not_congr ⟨fun ⟨_,st,hz⟩ => (section_eq tv st).symm ▸ hz,fun hz => ⟨_,tv,hz⟩⟩

theorem realization_forces_atom (law : Law V i b μ p d ρ) (ag : IU11122.RealAgreement V)
    (std : Standard V.toSets i b y c) (prod : Product V.toSets i b y c w e)
    (ker : Kernel V.toSets i b y c Q) (real : Realizes V.toSets i b y w e μ Q f) :
    AE V.toSets i b μ (fun x => HasAtom V.toSets y (V.app Q x)) := by
  have pr := law.1.2.1
  obtain ⟨h,part⟩ := full_agreement pr real.1 (local_standard law.1 (law_atomless law) ag std)
  obtain ⟨ν,gn,car⟩ := graph_push pr std.2.1 prod part
  obtain ⟨a,A,ma,read,mA,atom⟩ := graph_atom_locus law std prod ker part.1
  obtain ⟨B,comp⟩ := difference V.laws i A
  have mB := pr.1.2.2.1 _ _ _ pr.1.2.1 mA comp
  obtain ⟨r,cr⟩ := V.cartesian B y
  have mr := prod.2.2.1 r ⟨_,_,mB,std.2.1.2.1,cr⟩
  obtain ⟨t,mt,ct⟩ := cap_meas prod.2.1 mr ma
  have val := car t B mt mB (by
    intro x
    change _ ↔ _ ∧ V.mem (V.ordered x (V.app h x)) t
    rw [ct,prod_mem cr]
    constructor
    · intro mb
      have mx := ((comp _).mp mb).1
      have my := (part.1.1.2 _ mx).1
      exact ⟨mx,⟨mb,my⟩,(read _ _ mx my).mpr rfl⟩
    exact fun m => m.2.1.1)
  refine ⟨B,mB,?_,fun x mx nb => ⟨_,(part.1.1.2 _ mx).1,fun z =>
    nb ((comp _).mpr ⟨mx,fun hx => ((atom _).mp hx).2 z⟩)⟩⟩
  rw [← val]
  refine ((real.2 _).mp gn).2.2 _ mt ⟨V.empty,sigma_empty pr.1,pr.2.2.2.1,?_⟩
  intro x mx _
  by_cases mb : V.mem x B
  · refine ⟨V.singleton (V.app h x),?_,Classical.byContradiction fun ne =>
      ((comp _).mp mb).2 ((atom _).mpr ⟨mx,ne⟩)⟩
    intro z
    rw [graph_section part.1.1 read mx z,ct,prod_mem cr]
    tauto
  refine ⟨V.empty,?_,(ker.2.1 _ mx).2.2.2.1⟩
  intro z
  rw [ct,prod_mem cr]
  exact iff_of_false (V.laws.empty_spec _) fun hh => mb hh.2.1.1

end
end IU11121.Spectra.FreshRows
