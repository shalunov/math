import OrdinalLists1796

noncomputable section
namespace IU1796.WordHost
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

open IU1796.Groups InvariantsUniversality.ModelHistory

abbrev powerIndex := (2 ^ K : Cardinal.{u}).ord

def GroupEntry (G : Generic M C.{u}) {a : Ordinal.{u}} (L : W.{u}) (i : a.ToType)
    (D : WTests.{u}) : Prop :=
  ∃ x, Own M x ∧ G.holds (itemAt L i x) ∧ Same G x (pack D)

def OrdinalGroups (G : Generic M C.{u}) (P : WTests.{u} → Prop) :=
  (∃ L, OrdList G powerIndex L ∧
    (∀ i : Places.{u}, Has M i → ∃ D, Own M D ∧ P D ∧ Interpreted G D ∧ GroupEntry G L i D) ∧
    ∀ A, Own M A → P A → Interpreted G A ∧
      ∃ i : Places.{u}, Has M i ∧ ∃ D, Own M D ∧ P D ∧ GroupEntry G L i D ∧ ByMap G D A) ∧
  ∀ j : Places.{u}, Has M j → ∀ L, OrdList G j.toOrd.val L →
    ∃ A, Own M A ∧ P A ∧ Interpreted G A ∧
      ∀ i : j.toOrd.val.ToType, Has M i → ∀ D, Own M D → GroupEntry G L i D → ¬ByMap G D A

theorem ordinal_groups (k : AllKeys G) {P : WTests.{u} → Prop} (mn : Minimum G P) :
    OrdinalGroups G P := by
  obtain ⟨⟨U,o,_,s,c⟩,lo⟩ := mn
  obtain ⟨L,ord,e⟩ := k.1.2 _ o
  constructor
  · refine ⟨L,ord,fun i hi => ?_,fun A ha pa => ?_⟩
    · obtain ⟨D,hd,pd,r,t⟩ := s i hi
      exact ⟨D,hd,pd,r,_,(e i hi).2,(e i hi).1,t⟩
    · obtain ⟨p,i,hi,D,hd,pd,t,f⟩ := c A ha pa
      exact ⟨p,i,hi,D,hd,pd,⟨_,(e i hi).2,(e i hi).1,t⟩,f⟩
  · intro j hj Q hq
    obtain ⟨U',o',_,r⟩ := (k.2 _ hj).1 Q hq
    obtain ⟨A,ha,pa,s',b⟩ := (lo _ hj _ o').1
    refine ⟨A,ha,pa,s',fun i hi D hd a => ?_⟩
    obtain ⟨x,hx,w,t⟩ := a
    exact b i hi D hd ((r _ hi _ hx w).trans t)

def AllGroups (G : Generic M C.{u}) :=
  OrdinalGroups G CountableBased ∧
  OrdinalGroups G (fun A => CountableBased A ∧ Commuting A) ∧
  OrdinalGroups G (fun A => Based A ∧ Commuting A) ∧
  ∀ T : Set GroupIdentity, InternalLaws G T → NontrivialVariety.{u} T →
    OrdinalGroups G (fun A => CountableBased A ∧ Laws T A)

theorem all_groups (k : AllKeys G) (x : Extended G) : AllGroups G := by
  obtain ⟨_,a,b,c,_⟩ := x.2.1
  exact ⟨ordinal_groups k a,ordinal_groups k b,ordinal_groups k c,
    fun T t v => ordinal_groups k (x.2.2.2.2.2.1 T t v)⟩

end IU1796.WordHost
