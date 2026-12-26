import IU4102AddressSuccessorRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The physical word-to-slot bank at the already fixed address levels.
This is an input of the fixed raw layout, never an input telling us what
a word's value is. Values are read only from the recursion history. -/
structure PhysicalWordBank (w L i W : V) : Prop where
  distinct : ∀ j e e', val W j e → val W j e' → e = e'
  wordSlots : ∀ n j ell, rel L i n j → succ n ell →
    ∃ e, val W j e ∧ graph e (fun word => maps word ell w) (el w)

def PhysicalPick (w L W R i p n x : V) : Prop :=
  ∃ j t e g k, rel L i n j ∧ PhysicalPrefix w p n t ∧
    val W j e ∧ val e t k ∧ val R j g ∧ val g k x

def physicalPickF (w L W R i p n x : Nat) : F :=
  ex (ex (ex (ex (ex (both (relF (L+5) (i+5) (n+5) 4) <|
    both (physicalPrefixF (w+5) (p+5) (n+5) 3) <| both (valF (W+5) 4 2) <|
    both (valF 2 3 0) <| both (valF (R+5) 4 1) (valF 1 0 (x+5)))))))

theorem physicalPickS (s : Nat → V) (w L W R i p n x : Nat) :
    sat (physicalPickF w L W R i p n x) s ↔
      PhysicalPick (s w) (s L) (s W) (s R) (s i) (s p) (s n) (s x) := by
  simp only [physicalPickF,PhysicalPick,exS,andS,relS,physicalPrefixS,valS,push]

def PathOutput (w L W R i p f : V) : Prop :=
  fam f (el w) ∧ ∀ n x, val f n x ↔ n ∈ w ∧ PhysicalPick w L W R i p n x

def pathOutputF (w L W R i p f : Nat) : F :=
  both (rankFamF w f) (.all (.all (iffF (valF (f+2) 1 0)
    (both (.mem 1 (w+2)) (physicalPickF (w+2) (L+2) (W+2) (R+2) (i+2) (p+2) 1 0)))))

theorem pathOutputS (s : Nat → V) (w L W R i p f : Nat) :
    sat (pathOutputF w L W R i p f) s ↔ PathOutput (s w) (s L) (s W) (s R) (s i) (s p) (s f) := by
  simp only [pathOutputF,PathOutput,andS,rankFamS,sat,iffS,valS,physicalPickS,push]

theorem physicalPickExists (H : ZF V) {w a L W R i p n C : V} (hw : omega w)
    (lad : ladder w a L) (nw : n ∈ w) (path : maps p w w)
    (hR : fam R (el i)) (good : ∀ j g, val R j g → RankedRoster w C j g)
    (hW : PhysicalWordBank w L i W) (dom : ∀ k, LadderDomain L i k ↔ k ∈ w) :
    ∃ x, ∀ y, PhysicalPick w L W R i p n y ↔ y = x := by
  obtain ⟨j,nj⟩ := (dom n).mpr nw
  obtain ⟨ell,ellw,nel⟩ := hw.1.2 n nw
  obtain ⟨t,pt⟩ := pastExists H p ell
  have wt : maps t ell w := pastMaps path ((omegaOrd H hw).1 ell ellw) pt
  have tp : PhysicalPrefix w p n t := ⟨ell,ellw,nel,pt⟩
  obtain ⟨e,we,eh⟩ := hW.wordSlots n j ell nj nel
  obtain ⟨k,ek⟩ := total eh wt
  obtain ⟨g,rg⟩ := total hR (ladderRankBelow lad nj)
  obtain ⟨x,kx⟩ := total (good j g rg) (typed eh ek).2
  refine ⟨x,fun y => ⟨?_,fun e' => ⟨j,t,e,g,k,nj,tp,we,ek,rg,e'.symm ▸ kx⟩⟩⟩
  rintro ⟨j',u,e',g',l,nj',up,we',el,rg',ly⟩
  have jj := ladderRankUnique lad nj' nj
  subst j'
  obtain ⟨t',et⟩ := physicalPrefixExists H hw (p := p) nw
  have ut := ((et u).mp up).trans ((et t).mp tp).symm
  subst u
  have ee := hW.distinct j e' e we' we
  subst e'
  have gg := unique hR rg' rg
  subst g'
  have lk := unique eh el ek
  subst l
  exact unique (good j g rg) ly kx

theorem actualPathOutput (H : ZF V) {w a L C E Q W R i p : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (il : lim i) (path : maps p w w)
    (hR : fam R (el i)) (good : ∀ j g, val R j g → RankedRoster w C j g)
    (hW : PhysicalWordBank w L i W) (dom : ∀ k, LadderDomain L i k ↔ k ∈ w) :
    ∃ f, row C i f ∧ ∀ z, PathOutput w L W R i p z ↔ z = f := by
  obtain ⟨f,gf,ef⟩ := makeGraph (A := el w) (B := fun _ => True)
    H ⟨w,fun _ => Iff.rfl⟩ (PhysicalPick w L W R i p)
    (ex (both (pairF 1 2 0) (physicalPickF 3 4 5 6 7 8 2 0)))
    (push w (push L (push W (push R (push i fun _ => p)))))
    (by intros; simp only [exS,andS,pairS,physicalPickS,push])
    (fun _ _ _ _ => trivial) (fun _ nw => physicalPickExists H hw lad nw path hR good hW dom)
  have dc : LadderDomain L i = el w := funext fun x => propext (dom x)
  have fc : row C i f := by
    refine (limitDiagramRow tw ia il f).mpr ⟨dc.symm ▸ gf,?_⟩
    intro n j y nj ny
    obtain ⟨_,j',_,_,g,k,nj',_,_,_,rg,ky⟩ := (ef n y).mp ny
    exact (ladderRankUnique lad nj' nj) ▸ (typed (good j' g rg) ky).2
  exact ⟨f,fc,fun z => ⟨fun ⟨gz,ez⟩ => graphValUnique H gz gf
    (fun n y => (ez n y).trans (ef n y).symm),fun e => e.symm ▸ ⟨gf,ef⟩⟩⟩

def AddressLimitRoster (w C L W R i D F' : V) : Prop :=
  RankedRoster w C i F' ∧ ∀ k f, val F' k f ↔ k ∈ w ∧
    ∃ p, val D k p ∧ PathOutput w L W R i p f

def addressLimitRosterF (w C L W R i D F' : Nat) : F :=
  both (rankedRosterF w C i F') (.all (.all (iffF (valF (F'+2) 1 0)
    (both (.mem 1 (w+2)) (ex (both (valF (D+3) 2 0)
      (pathOutputF (w+3) (L+3) (W+3) (R+3) (i+3) 0 1)))))))

theorem addressLimitRosterS (s : Nat → V) (w C L W R i D F' : Nat) :
    sat (addressLimitRosterF w C L W R i D F') s ↔
      AddressLimitRoster (s w) (s C) (s L) (s W) (s R) (s i) (s D) (s F') := by
  simp only [addressLimitRosterF,AddressLimitRoster,andS,rankedRosterS,sat,iffS,valS,
    exS,pathOutputS,push]

/-- Evaluate all paths through a single actual addressed tree, collecting
literal codes in its actual limit row without choosing prefix values. -/
theorem actualAddressLimitRoster (H : ZF V) {w a L C E Q W R i D : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (il : lim i)
    (hR : fam R (el i)) (good : ∀ j g, val R j g → RankedRoster w C j g)
    (hW : PhysicalWordBank w L i W) (dom : ∀ k, LadderDomain L i k ↔ k ∈ w)
    (gd : graph D (el w) (fun p => maps p w w)) :
    ∃ F', ∀ F'', AddressLimitRoster w C L W R i D F'' ↔ F'' = F' := by
  obtain ⟨F',gf,ef⟩ := makeGraph (A := el w) (B := row C i) H ⟨w,fun _ => Iff.rfl⟩
    (fun k f => ∃ p, val D k p ∧ PathOutput w L W R i p f)
    (ex (both (pairF 1 2 0) (ex (both (valF 9 3 0) (pathOutputF 4 5 6 7 8 0 1)))))
    (push w (push L (push W (push R (push i fun _ => D)))))
    (by intros; simp only [exS,andS,pairS,valS,pathOutputS,push])
    (by
      rintro k f _ ⟨p,kp,pf⟩
      obtain ⟨g,cg,eg⟩ := actualPathOutput H hw lad tw ia il (typed gd kp).2 hR good hW dom
      exact ((eg f).mp pf).symm ▸ cg)
    (by
      intro k kw
      obtain ⟨p,kp⟩ := total gd kw
      obtain ⟨g,_,eg⟩ := actualPathOutput H hw lad tw ia il (typed gd kp).2 hR good hW dom
      refine ⟨g,fun z => ⟨?_,fun e => ⟨p,kp,(eg z).mpr e⟩⟩⟩
      rintro ⟨q,kq,qz⟩
      exact (eg z).mp ((unique gd kq kp) ▸ qz))
  exact ⟨F',fun F'' => ⟨fun ⟨h,e⟩ => graphValUnique H h gf
    (fun k y => (e k y).trans (ef k y).symm),fun e => e.symm ▸ ⟨gf,ef⟩⟩⟩

end IU4102.Native
