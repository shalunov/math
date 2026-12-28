import IU4101InternalAddressMaskBank
import IU4102PhysicalChildSupply
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

/-- Rung ownership always uses the original diagram, even when the
carriers and their streams are restricted to a much shorter cut. -/
def RungAt (a L i n : V) : Prop := ∃ l, l ∈ a ∧ rel L l n i

def rungAtF (a L i n : Nat) : IU4102.F :=
  ex (both (.mem 0 (a+1)) (relF (L+1) 0 (n+1) (i+1)))

theorem rungAtS (s : Nat → V) (a L i n : Nat) :
    sat (rungAtF a L i n) s ↔ RungAt (s a) (s L) (s i) (s n) := by
  simp only [rungAtF,RungAt,exS,andS,sat,relS,push]

def PhysicalRow (w a L W i f u : V) : Prop :=
  (¬ (∃ n, RungAt a L i n)) ∧ u = f ∨
    ∃ n e, RungAt a L i n ∧ val W i e ∧ fam u (el w) ∧
      ∀ k x, val u k x ↔ k ∈ w ∧ AddressWordLast e f n k x

def physicalRowF (w a L W i f u : Nat) : IU4102.F :=
  alt (both (.imp (ex (rungAtF (a+1) (L+1) (i+1) 0)) .bot) (.eq u f))
    (ex (ex (both (rungAtF (a+2) (L+2) (i+2) 1) (both (valF (W+2) (i+2) 0)
      (both (rankFamF (w+2) (u+2)) (.all (.all (iffF (valF (u+4) 1 0)
        (both (.mem 1 (w+4)) (addressWordLastF 2 (f+4) 3 1 0))))))))))

theorem physicalRowS (s : Nat → V) (w a L W i f u : Nat) :
    sat (physicalRowF w a L W i f u) s ↔
      PhysicalRow (s w) (s a) (s L) (s W) (s i) (s f) (s u) := by
  simp only [physicalRowF,PhysicalRow,orS,andS,exS,rungAtS,valS,rankFamS,
    iffS,sat,addressWordLastS,push]

theorem rung_mem_omega {w a L i n : V} (lad : ladder w a L)
    (space : SpacedLadders w a L) (rung : RungAt a L i n) : n ∈ w := by
  obtain ⟨l,la,g,lg,ni⟩ := rung
  exact (space.omegaSlots l la (typed lad.1 lg).1.2 n).mp ⟨i,g,lg,ni⟩

theorem physical_row_unique (H : ZF V) {w a L W i f u v : V}
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (hu : PhysicalRow w a L W i f u) (hv : PhysicalRow w a L W i f v) : u = v := by
  rcases hu with ⟨none,rfl⟩|⟨n,e,r,ie,ug,ru⟩
  · rcases hv with ⟨_,rfl⟩|⟨m,_,rm,_⟩
    · rfl
    · exact (none ⟨m,rm⟩).elim
  rcases hv with ⟨none,_⟩|⟨m,d,⟨l',la',mi⟩,id',vg,rv⟩
  · exact (none ⟨n,r⟩).elim
  obtain ⟨l,la,ni⟩ := r
  have mn := (space.noOverlap l' l m n i la' la mi ni).2
  have de := bank.distinct i d e id' ie
  subst m
  subst d
  exact graphValUnique H ug vg fun k x => (ru k x).trans (rv k x).symm

theorem physical_row_exists (H : ZF V) {w a L W i f K : V}
    (hw : omega w) (lad : ladder w a L)
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (fm : maps f w K) : ∃ u, PhysicalRow w a L W i f u := by
  classical
  by_cases ex : ∃ n, RungAt a L i n
  · obtain ⟨n,r⟩ := ex
    obtain ⟨ell,_,sn⟩ := hw.1.2 n (rung_mem_omega lad space r)
    obtain ⟨l,la,ni⟩ := r
    obtain ⟨e,ie,eg,eo,ei⟩ := bank.slots l n i ell la ni sn
    obtain ⟨u,ug,ru⟩ := address_word_last_bank H sn eg eo ei fm
    exact ⟨u,.inr ⟨n,e,⟨l,la,ni⟩,ie,IU4101.retype ug (fun _ _ _ => trivial),ru⟩⟩
  · exact ⟨f,.inl ⟨ex,rfl⟩⟩

def PhysicalTable (w a L W I F U : V) : Prop :=
  fam U (el I) ∧ ∀ i u, val U i u ↔ i ∈ I ∧ ∃ f, val F i f ∧ PhysicalRow w a L W i f u

def physicalTableF (w a L W I F U : Nat) : IU4102.F :=
  both (rankFamF I U) (.all (.all (iffF (valF (U+2) 1 0)
    (both (.mem 1 (I+2)) (ex (both (valF (F+3) 2 0)
      (physicalRowF (w+3) (a+3) (L+3) (W+3) 2 0 1)))))))

theorem physicalTableS (s : Nat → V) (w a L W I F U : Nat) :
    sat (physicalTableF w a L W I F U) s ↔
      PhysicalTable (s w) (s a) (s L) (s W) (s I) (s F) (s U) := by
  simp only [physicalTableF,PhysicalTable,andS,rankFamS,sat,iffS,valS,exS,physicalRowS,push]

theorem physical_table_exists (H : ZF V) {w a L W I F : V}
    (hw : omega w) (lad : ladder w a L)
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (ff : fam F (el I)) (types : ∀ i f, val F i f → ∃ K, maps f w K) :
    ∃ U, PhysicalTable w a L W I F U := by
  apply makeGraph (A := el I) (B := fun _ => True) H ⟨I,fun _ => Iff.rfl⟩
    (fun i u => ∃ f, val F i f ∧ PhysicalRow w a L W i f u)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (physicalRowF 5 6 7 8 3 0 1)))))
    (push F (push w (push a (push L fun _ => W))))
    (by intros; simp only [exS,andS,pairS,valS,physicalRowS,push])
    (fun _ _ _ _ => trivial)
  intro i ii
  obtain ⟨f,fi⟩ := total ff ii
  obtain ⟨K,fm⟩ := types i f fi
  obtain ⟨u,ru⟩ := physical_row_exists (i := i) H hw lad space bank fm
  refine ⟨u,fun v => ⟨?_,fun e => ⟨f,fi,e.symm ▸ ru⟩⟩⟩
  rintro ⟨g,gi,rv⟩
  exact physical_row_unique H space bank (unique ff gi fi ▸ rv) ru

theorem physical_table_row {w a L W I F U i f u : V}
    (ff : fam F (el I)) (tab : PhysicalTable w a L W I F U)
    (fi : val F i f) (ui : val U i u) : PhysicalRow w a L W i f u := by
  obtain ⟨_,g,gi,row'⟩ := (tab.2 i u).mp ui
  exact unique ff gi fi ▸ row'

theorem physical_table_maps {w a L W I F U i f u K : V}
    (ff : fam F (el I)) (tab : PhysicalTable w a L W I F U)
    (fi : val F i f) (ui : val U i u) (fm : maps f w K) : maps u w K := by
  rcases physical_table_row ff tab fi ui with ⟨_,rfl⟩|⟨n,e,_,_,ug,read⟩
  · exact fm
  refine IU4101.retype ug ?_
  intro k x kv
  obtain ⟨_,_,_,_,_,dx⟩ := (read k x).mp kv
  exact (typed fm dx).2

theorem physical_table_range {w a L W I F U i f u k x : V}
    (ff : fam F (el I)) (tab : PhysicalTable w a L W I F U)
    (fi : val F i f) (ui : val U i u) (kx : val u k x) : ∃ d, val f d x := by
  rcases physical_table_row ff tab fi ui with ⟨_,rfl⟩|⟨n,e,_,_,_,read⟩
  · exact ⟨k,kx⟩
  obtain ⟨_,_,d,_,_,dx⟩ := (read k x).mp kx
  exact ⟨d,dx⟩

theorem physical_table_last {w a L W I F U i f u l n e word k d x : V}
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (ff : fam F (el I)) (tab : PhysicalTable w a L W I F U)
    (fi : val F i f) (ui : val U i u) (la : l ∈ a) (ni : rel L l n i)
    (ie : val W i e) (kw : k ∈ w) (wk : val e word k) (nd : val word n d)
    (dx : val f d x) : val u k x := by
  rcases physical_table_row ff tab fi ui with ⟨none,_⟩|⟨m,b,⟨l',la',mi⟩,ib,_,read⟩
  · exact (none ⟨n,l,la,ni⟩).elim
  have mn := (space.noOverlap l' l m n i la' la mi ni).2
  have be := bank.distinct i b e ib ie
  subst m
  subst b
  exact (read k x).mpr ⟨kw,word,d,wk,nd,dx⟩

/-- Every carried digit occurs above every physical parent of the rung. -/
theorem physical_table_child (H : ZF V) {w a L W I F U i f u r n q m d x : V}
    (hw : omega w) (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (ff : fam F (el I)) (tab : PhysicalTable w a L W I F U)
    (fi : val F i f) (ui : val U i u) (stem : ParentStem w a L i r n q)
    (mw : m ∈ w) (dw : d ∈ w) (dx : val f d x) :
    ∃ k, k ∈ w ∧ PhysicalParent w a L W i k r m ∧ val u k x := by
  obtain ⟨l,la,nw,qw,sq,ni,qr⟩ := stem
  obtain ⟨ell,_,sn⟩ := hw.1.2 n nw
  obtain ⟨e,ie,eg,_,_⟩ := bank.slots l n i ell la ni sn
  obtain ⟨g,rg,gg,go,_⟩ := bank.slots l q r n la qr sq
  obtain ⟨h,hm⟩ := go m mw
  have hh := (typed gg hm).1
  obtain ⟨t,at'⟩ := appendExists H h n d
  obtain ⟨k,tk⟩ := total eg (appendMaps H hh sn dw at')
  have kw := (typed eg tk).2
  exact ⟨k,kw,⟨n,q,t,h,e,g,⟨l,la,nw,qw,sq,ni,qr⟩,ie,tk,appendIsPast H hh at',rg,hm⟩,
    physical_table_last space bank ff tab fi ui la ni ie kw tk
      ((appendRead H at').mpr (.inr ⟨rfl,rfl⟩)) dx⟩

/-- No value is lost at a cut, including a cut through a non-root rung. -/
theorem physical_table_value (H : ZF V) {w a L W I F U i f u K x : V}
    (hw : omega w) (lad : ladder w a L)
    (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (ff : fam F (el I)) (tab : PhysicalTable w a L W I F U)
    (fi : val F i f) (ui : val U i u) (fm : maps f w K) :
    (∃ k, val u k x) ↔ ∃ d, val f d x := by
  refine ⟨fun ⟨_,kx⟩ => physical_table_range ff tab fi ui kx,?_⟩
  rintro ⟨d,dx⟩
  rcases physical_table_row ff tab fi ui with ⟨_,rfl⟩|⟨n,e,r,ie,_,read⟩
  · exact ⟨d,dx⟩
  obtain ⟨ell,_,sn⟩ := hw.1.2 n (rung_mem_omega lad space r)
  obtain ⟨l,la,ni⟩ := r
  obtain ⟨b,ib,eg,_,_⟩ := bank.slots l n i ell la ni sn
  have be := bank.distinct i b e ib ie
  subst b
  obtain ⟨t,gt,rt⟩ := IU4101.constantGraph (A := el ell) (B := el w) H
    ⟨ell,fun _ => Iff.rfl⟩ (c := d) (typed fm dx).1
  obtain ⟨k,tk⟩ := total eg gt
  exact ⟨k,(read k x).mpr ⟨(typed eg tk).2,t,d,tk,(rt n d).mpr ⟨succMem sn,rfl⟩,dx⟩⟩

end IU4101InternalCollapse
