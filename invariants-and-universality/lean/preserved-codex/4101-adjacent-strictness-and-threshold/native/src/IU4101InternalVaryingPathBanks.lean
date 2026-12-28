import IU4101InternalTaggedGroundPaths
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def BankSection (w A g s : V) : Prop :=
  maps s A w ∧ ∀ x n : V, val s x n ↔ x ∈ A ∧ FirstReadback g w x n

def bankSectionF (w A g s : Nat) : IU4102.F :=
  both (mapsF s A w) (.all (.all (iffF (valF (s+2) 1 0) (both (.mem 1 (A+2))
    (firstReadbackF (g+2) (w+2) 1 0)))))

theorem bankSectionS (env : Nat → V) (w A g s : Nat) :
    sat (bankSectionF w A g s) env ↔ BankSection (env w) (env A) (env g) (env s) := by
  simp only [bankSectionF,BankSection,andS,mapsS,sat,valS,iffS,firstReadbackS,push]

def SectionsAt (w A F i y : V) : Prop :=
  ∃ B g : V, val A i B ∧ val F i g ∧ BankSection w B g y

def sectionsAtF (w A F i y : Nat) : IU4102.F :=
  ex (ex (both (valF (A+2) (i+2) 1) (both (valF (F+2) (i+2) 0)
    (bankSectionF (w+2) 1 0 (y+2)))))

theorem sectionsAtS (env : Nat → V) (w A F i y : Nat) :
    sat (sectionsAtF w A F i y) env ↔ SectionsAt (env w) (env A) (env F) (env i) (env y) := by
  simp only [sectionsAtF,SectionsAt,exS,andS,valS,bankSectionS,push]

theorem section_bank (H : ZF V) {I w A F : V} (hw : omega w)
    (ag : fam A (el I)) (fg : fam F (el I))
    (legal : ∀ i B g : V, val A i B → val F i g →
      maps g w B ∧ ∀ x : V, x ∈ B → ∃ n : V, val g n x) :
    ∃ S : V, fam S (el I) ∧ ∀ i s : V, val S i s ↔ i ∈ I ∧ SectionsAt w A F i s := by
  apply makeGraph H ⟨I,fun _ => Iff.rfl⟩ (SectionsAt w A F)
    (ex (both (pairF 1 2 0) (sectionsAtF 3 4 5 2 0)))
    (push w (push A fun _ => F))
    (by intros; simp only [exS,andS,pairS,sectionsAtS,push])
    (fun _ _ _ _ => trivial)
  intro i ii
  obtain ⟨B,ib⟩ := total ag ii
  obtain ⟨g,ig⟩ := total fg ii
  obtain ⟨gm,onto⟩ := legal i B g ib ig
  obtain ⟨s,sm,read⟩ := collapse_selector H hw gm onto
  refine ⟨s,fun t => ⟨?_,fun e => ⟨B,g,ib,ig,e.symm ▸ (show BankSection w B g s from ⟨sm,read⟩)⟩⟩⟩
  rintro ⟨B',g',ib',ig',tsec⟩
  have eb := unique ag ib' ib
  have eg := unique fg ig' ig
  subst B'
  subst g'
  exact graphValUnique H tsec.1 sm fun x n => (tsec.2 x n).trans (read x n).symm

def VaryingOriginalPath (w A b : V) : Prop :=
  fam b (el w) ∧ ∀ i x : V, val b i x → ∃ B : V, val A i B ∧ x ∈ B

theorem varying_path_numerical (H : ZF V) {w A F S b : V}
    (ag : fam A (el w)) (sg : fam S (el w))
    (sections : ∀ i s : V, val S i s → SectionsAt w A F i s)
    (bf : VaryingOriginalPath w A b) :
    ∃ p : V, maps p w w ∧ ∀ i n : V, val p i n ↔ i ∈ w ∧
      ∃ x s : V, val b i x ∧ val S i s ∧ val s x n := by
  apply makeGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun i n => ∃ x s : V, val b i x ∧ val S i s ∧ val s x n)
    (ex (both (pairF 1 2 0) (ex (ex (both (valF 5 4 1) (both (valF 6 4 0) (valF 0 1 2)))))))
    (push b fun _ => S) (by intros; simp only [exS,andS,pairS,valS,push]) ?_ ?_
  · rintro i _ _ ⟨_,s,_,si,v⟩
    obtain ⟨_,_,_,_,sec⟩ := sections i s si
    exact (typed sec.1 v).2
  · intro i iw
    obtain ⟨x,bx⟩ := total bf.1 iw
    obtain ⟨B,iB,xb⟩ := bf.2 i x bx
    obtain ⟨s,is⟩ := total sg iw
    obtain ⟨C,_,iC,_,sec⟩ := sections i s is
    have e := unique ag iC iB
    subst C
    obtain ⟨n,nv⟩ := total sec.1 xb
    refine ⟨n,fun j => ⟨?_,fun e => ⟨x,s,bx,is,e.symm ▸ nv⟩⟩⟩
    rintro ⟨y,t,by',it,tj⟩
    have eg := unique sg it is
    have ex' := unique bf.1 by' bx
    subst t
    subst y
    exact unique sec.1 tj nv


def VaryingNumericalPath (w S b p : V) : Prop :=
  maps p w w ∧ ∀ i n : V, val p i n ↔ i ∈ w ∧
    ∃ x s : V, val b i x ∧ val S i s ∧ val s x n

def varyingNumericalPathF (w S b p : Nat) : IU4102.F :=
  both (mapsF p w w) (.all (.all (iffF (valF (p+2) 1 0)
    (both (.mem 1 (w+2)) (ex (ex (both (valF (b+4) 3 1)
      (both (valF (S+4) 3 0) (valF 0 1 2)))))))))

theorem varyingNumericalPathS (env : Nat → V) (w S b p : Nat) :
    sat (varyingNumericalPathF w S b p) env ↔
      VaryingNumericalPath (env w) (env S) (env b) (env p) := by
  simp only [varyingNumericalPathF,VaryingNumericalPath,mapsS,exS,andS,iffS,sat,valS,push]

theorem varying_path_roster (H : ZF V) {w A F S K f : V}
    (ag : fam A (el w)) (sg : fam S (el w)) (ff : maps f w K)
    (sections : ∀ i s : V, val S i s → SectionsAt w A F i s)
    (legal : ∀ b : V, b ∈ K → VaryingOriginalPath w A b) :
    ∃ R : V, graph R (el w) (fun p => maps p w w) ∧
      ∀ i p : V, val R i p ↔ i ∈ w ∧ ∃ b : V, val f i b ∧ VaryingNumericalPath w S b p := by
  apply makeGraph (A := el w) (B := fun p => maps p w w) H ⟨w,fun _ => Iff.rfl⟩
    (fun i p => ∃ b : V, val f i b ∧ VaryingNumericalPath w S b p)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (varyingNumericalPathF 5 6 0 1)))))
    (push f (push w fun _ => S)) (by intros; simp only [exS,andS,pairS,valS,varyingNumericalPathS,push])
    (fun _ _ _ ⟨_,_,h⟩ => h.1)
  intro i iw
  obtain ⟨b,ib⟩ := total ff iw
  obtain ⟨p,pm,draw⟩ := varying_path_numerical H ag sg sections (legal b (typed ff ib).2)
  refine ⟨p,fun q => ⟨?_,fun e => ⟨b,ib,e.symm ▸ (show VaryingNumericalPath w S b p from ⟨pm,draw⟩)⟩⟩⟩
  rintro ⟨b',bv,qr⟩
  have e := unique ff bv ib
  subst b'
  exact graphValUnique H qr.1 pm fun n k => (qr.2 n k).trans (draw n k).symm

end IU4101InternalCollapse
