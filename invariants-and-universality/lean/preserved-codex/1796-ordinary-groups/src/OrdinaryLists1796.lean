import EvaluatedLists1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open IU1796.WordHost InvariantsUniversality.ModelHistory

def ListData (M : Hull.{u}) :=
  Axis M powerIndex ∧ Selection M powerIndex ∧
    ∀ j : Places.{u}, Has M j → Axis M j.toOrd.val

theorem list_data : ∀ᶠ M in club, ListData.{u} M :=
  (axis powerIndex).and ((selection powerIndex).and (diagonalS fun j : Places.{u} =>
    axis j.toOrd.val))

theorem change_domain {J K U F : SetObj.{u}} (e : J.Equiv K) (w : SetFunction J U F) :
    SetFunction K U F := by
  constructor
  · intro z hz
    obtain ⟨x,hx,t⟩ := w.1 z hz
    exact ⟨x,(PSet.Mem.congr_right e).mp hx,t⟩
  exact fun x hx => w.2 x ((PSet.Mem.congr_right e).mpr hx)

/-- The only host interpretation used here is equality with a represented
package. The quantifiers over lists and their domains use ordinary sets. -/
def OrdinaryLists (H : FilterOn M Cube.Condition.{u}) (P : WTests.{u} → Prop) :=
  (∃ F, ListIn H powerIndex F ∧
    (∀ i ∈ dom M powerIndex, ∃ D, Own M D ∧ P D ∧ OrdinaryGroup H D ∧
      pairSet i (read H (pack D)) ∈ F) ∧
    ∀ A, Own M A → P A → OrdinaryGroup H A ∧
      ∃ i ∈ dom M powerIndex, ∃ D, Own M D ∧ P D ∧ OrdinaryGroup H D ∧
        pairSet i (read H (pack D)) ∈ F ∧ ReceivesOrdinary H A D) ∧
  ∀ J ∈ dom M powerIndex, ∀ F ∈ extension H, SetFunction J (extension H) F →
    ∃ A, Own M A ∧ P A ∧ OrdinaryGroup H A ∧
      ∀ i ∈ J, ∀ D, Own M D → Based D → pairSet i (read H (pack D)) ∈ F →
        ¬ReceivesOrdinary H A D

theorem ordinary_lists (l : Linked H m) (r : RealizesAll H G) (b : ListData M) (k : Ready G)
    {P : WTests.{u} → Prop} (s : ∀ D, P D → Based D) (v : OrdinalGroups G P) :
    OrdinaryLists H P := by
  obtain ⟨⟨L,o,a,t⟩,lo⟩ := v
  have p := dom_spans M powerIndex
  constructor
  · obtain ⟨F,w,c⟩ := project_list l b.1 b.2.1 o
    refine ⟨F,w,fun i hi => ?_,fun A ha pa => ?_⟩
    · obtain ⟨j,e⟩ := (p i).mp hi
      obtain ⟨D,hd,pd,_,z⟩ := a j.val j.property
      exact ⟨D,hd,pd,(r.1 D hd (s D pd)).1,(PSet.Mem.congr_left
        (pairSet_congr e (.refl _))).mpr ((c _ j.property D (k.code D hd)).mp z)⟩
    · obtain ⟨_,i,hi,D,hd,pd,z,y⟩ := t A ha pa
      exact ⟨(r.1 A ha (s A pa)).1,_,p.mem ⟨i,hi⟩,D,hd,pd,(r.1 D hd (s D pd)).1,
        (c i hi D (k.code D hd)).mp z,(r.2 A ha (s A pa) D hd (s D pd)).mp y⟩
  · intro J hJ F hF g
    obtain ⟨j,e⟩ := (p J).mp hJ
    have u := b.2.2 j.val j.property
    have w : ListIn H j.val.toOrd.val F := ⟨hF,change_domain e g⟩
    obtain ⟨Q,hq,z⟩ := readback_list l u w
    obtain ⟨A,ha,pa,_,v⟩ := lo _ j.property Q hq
    refine ⟨A,ha,pa,(r.1 A ha (s A pa)).1,fun i hi D hd bd y f => ?_⟩
    obtain ⟨x,c⟩ := (dom_spans M j.val.toOrd.val i).mp ((PSet.Mem.congr_right e).mp hi)
    have g' := (PSet.Mem.congr_right z).mp
      ((PSet.Mem.congr_left (pairSet_congr c (.refl _))).mp y)
    exact v _ x.property D hd ((entry_iff l u x.property hq.1 (k.code D hd)).mpr g')
      ((r.2 A ha (s A pa) D hd bd).mpr f)

def FourLists (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u}) :=
  OrdinaryLists H CountableBased ∧
  OrdinaryLists H (fun A => CountableBased A ∧ Commuting A) ∧
  OrdinaryLists H (fun A => Based A ∧ Commuting A) ∧
  ∀ T : Set GroupIdentity, InternalLaws G T → NontrivialVariety.{u} T →
    OrdinaryLists H (fun A => CountableBased A ∧ Laws T A)

theorem four_lists (l : Linked H m) (r : RealizesAll H G) (b : ListData M)
    (k : Ready G) (v : AllGroups G) : FourLists H G :=
  ⟨ordinary_lists l r b k (fun _ h => h.1) v.1,
    ordinary_lists l r b k (fun _ h => h.1.1) v.2.1,
    ordinary_lists l r b k (fun _ h => h.1) v.2.2.1,
    fun T t nt => ordinary_lists l r b k (fun _ h => h.1.1) (v.2.2.2 T t nt)⟩

end IU1796.OrdinaryGroups
