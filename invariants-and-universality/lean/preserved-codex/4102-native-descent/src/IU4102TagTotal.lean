import IU4102BoundedTags
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TagTotalAt (C U T i : V) : Prop :=
  ∀ x, row C i x → ∃ y, ∀ v, BoundedTag U T i x v ↔ v = y

def tagTotalF (C U T i : Nat) : F :=
  .all (.imp (rowF (C+1) (i+1) 0) (ex (.all
    (iffF (boundedTagF (U+3) (T+3) (i+3) 2 0) (.eq 0 1)))))

theorem tagTotalS (s : Nat → V) (C U T i : Nat) :
    sat (tagTotalF C U T i) s ↔ TagTotalAt (s C) (s U) (s T) (s i) := by
  simp only [tagTotalF,TagTotalAt,sat,rowS,exS,iffS,boundedTagS,push]

theorem zeroTagEq {U T L b i x y : V} (vi : void i) :
    TagEquation U T L b i x y ↔ val b x y := by
  refine ⟨?_,fun h => .inl ⟨vi,h⟩⟩
  rintro (e|⟨j,s,_⟩|e)
  · exact e.2
  · exact (vi j ((s j).mpr (.inr rfl))).elim
  · exact (e.1.1 vi).elim

theorem succTagEq (H : ZF V) {U T L b i j x y : V} (s : succ j i) :
    TagEquation U T L b i x y ↔
      ∀ n v u, val x n v → val y n u → BoundedTag U T j v u := by
  refine ⟨?_,fun h => .inr (.inl ⟨j,s,h⟩)⟩
  rintro (e|⟨k,s',h⟩|e)
  · exact (e.1 j ((s j).mpr (.inr rfl))).elim
  · exact (succUniq H s' s) ▸ h
  · exact (e.1.2 ⟨j,s⟩).elim

theorem limTagEq {U T L b i x y : V} (li : lim i) :
    TagEquation U T L b i x y ↔
      ∀ n j v u, rel L i n j → val x n v → val y n u → BoundedTag U T j v u := by
  refine ⟨?_,fun h => .inr (.inr ⟨li,h⟩)⟩
  rintro (e|⟨j,s,_⟩|e)
  · exact (li.1 e.1).elim
  · exact (li.2 ⟨j,s⟩).elim
  · exact e.2

theorem tagUnique {C U T i x y y' : V} (h : TagTotalAt C U T i)
    (hx : row C i x) (v : BoundedTag U T i x y) (v' : BoundedTag U T i x y') :
    y = y' := by
  obtain ⟨z,e⟩ := h x hx
  exact ((e y).mp v).trans ((e y').mp v').symm

def TagPick (U T L r i n y : V) (isLim : Bool) : Prop :=
  ∃ j x, (if isLim then rel L i n j else j = i) ∧ val r n x ∧ BoundedTag U T j x y

def tagRankF (L i n j : Nat) (isLim : Bool) : F :=
  if isLim then relF L i n j else .eq j i

theorem tagRankS (s : Nat → V) (L i n j : Nat) (isLim : Bool) :
    sat (tagRankF L i n j isLim) s ↔
      (if isLim then rel (s L) (s i) (s n) (s j) else s j = s i) := by
  cases isLim <;> simp only [tagRankF,Bool.false_eq_true,ite_false,ite_true,relS,sat]

def tagPickF (U T L r i n y : Nat) (isLim : Bool) : F :=
  ex <| ex <| both (tagRankF (L+2) (i+2) (n+2) 1 isLim) <|
  both (valF (r+2) (n+2) 0) (boundedTagF (U+2) (T+2) 1 0 (y+2))

theorem tagPickS (s : Nat → V) (U T L r i n y : Nat) (isLim : Bool) :
    sat (tagPickF U T L r i n y isLim) s ↔
      TagPick (s U) (s T) (s L) (s r) (s i) (s n) (s y) isLim := by
  simp only [tagPickF,TagPick,exS,andS,tagRankS,valS,boundedTagS,push]

/-- Internal Replacement combines the evaluated predecessor entries
with their named schedule, rather than choosing a code for each equivalence class. -/
theorem tagPickGraph (H : ZF V) {U T L C r i : V} {D B : V → Prop}
    (isLim : Bool) (gr : fam r D)
    (ranks : ∀ k, D k → ∃ j, ∀ u, (if isLim then rel L i k u else u = i) ↔ u = j)
    (prev : ∀ k j x, (if isLim then rel L i k j else j = i) → val r k x →
      TagTotalAt C U T j ∧ row C j x)
    (typedOut : ∀ k j x y, (if isLim then rel L i k j else j = i) →
      val r k x → BoundedTag U T j x y → B y) :
    ∃ q, graph q D B ∧ ∀ k y, val q k y ↔ D k ∧ TagPick U T L r i k y isLim := by
  exact makeGraph (A := D) (B := B) H (graphDomain H gr)
    (fun k y => TagPick U T L r i k y isLim)
    (ex (both (pairF 1 2 0) (tagPickF 3 4 5 6 7 2 0 isLim)))
    (push U (push T (push L (push r fun _ => i))))
    (by intros; simp only [exS,andS,pairS,tagPickS,push])
    (by
      rintro k y _ ⟨j,x,kj,kx,xy⟩
      exact typedOut k j x y kj kx xy)
    (by
      intro k hk
      obtain ⟨j,eqj⟩ := ranks k hk
      obtain ⟨x,kx⟩ := total gr hk
      have jr := (eqj j).mpr rfl
      have h := prev k j x jr kx
      obtain ⟨y,eqy⟩ := h.1 x h.2
      refine ⟨y,fun z => ⟨?_,fun e => ⟨j,x,jr,kx,(eqy z).mpr e⟩⟩⟩
      rintro ⟨j',x',jr',kx',hx'⟩
      have j'e := (eqj j').mp jr'
      have x'e := unique gr kx' kx
      subst j'
      subst x'
      exact (eqy z).mp hx')

theorem tagStepTotal (H : ZF V) {w a L C E Q b U T z i : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (vi : le i a)
    (vz : void z) (gb : graph b (row C z) (row C z))
    (tag : TagTable a C L b U T) (ih : ∀ j, j ∈ i → TagTotalAt C U T j) :
    TagTotalAt C U T i := by
  intro x cx
  by_cases zi : void i
  · have iz := ext H (a := i) (b := z) fun k =>
      ⟨fun h => (zi k h).elim,fun h => (vz k h).elim⟩
    subst i
    obtain ⟨y,by'⟩ := total gb cx
    have cy := (typed gb by').2
    refine ⟨y,fun u => ⟨?_,?_⟩⟩
    · intro h
      exact unique gb ((zeroTagEq vz).mp ((tag.eq z x u vi cx (tag.types z x u h).2.2).mp h)) by'
    · intro e
      subst u
      exact (tag.eq z x y vi cx cy).mpr ((zeroTagEq vz).mpr by')
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,sj⟩ := si
    have ji := (sj j).mpr (.inr rfl)
    have gx := (successorDiagramRow H tw vi sj x).mp cx
    have prev (k j' u : V) (e : j' = j) (h : val x k u) :
        TagTotalAt C U T j' ∧ row C j' u := e.symm ▸ ⟨ih j ji,(typed gx h).2⟩
    obtain ⟨y,gy,ey⟩ := tagPickGraph (U := U) (T := T) (L := L) (C := C) (i := j)
      (B := row C j) H false (retype gx (fun _ _ _ => trivial))
      (fun _ _ => ⟨j,fun _ => Iff.rfl⟩) prev
      (fun _ j' u v e _ h => e ▸ (tag.types j' u v h).2.2)
    have cy := (successorDiagramRow H tw vi sj y).mpr gy
    have sound (k u v : V) (kx : val x k u) (ky : val y k v) : BoundedTag U T j u v := by
      obtain ⟨_,j',u',e,kx',tag'⟩ := (ey k v).mp ky
      have eq := unique gx kx' kx
      subst j'
      subst u'
      exact tag'
    have hy := (tag.eq i x y vi cx cy).mpr ((succTagEq H sj).mpr sound)
    refine ⟨y,fun u => ⟨?_,fun e => e.symm ▸ hy⟩⟩
    intro hu
    have cu := (tag.types i x u hu).2.2
    have gu := (successorDiagramRow H tw vi sj u).mp cu
    have hU := (succTagEq H sj).mp ((tag.eq i x u vi cx cu).mp hu)
    apply graphValUnique H gu gy
    intro k v
    have same (z z' r : V) (kx : val x k r) (ku : val u k z) (ky : val y k z') : z = z' :=
      tagUnique (ih j ji) (typed gx kx).2 (hU k r z kx ku) (sound k r z' kx ky)
    constructor
    · intro h
      obtain ⟨r,kr⟩ := total gx (typed gu h).1
      obtain ⟨z,kz⟩ := total gy (typed gu h).1
      exact (same v z r kr h kz).symm ▸ kz
    · intro h
      obtain ⟨r,kr⟩ := total gx (typed gy h).1
      obtain ⟨z,kz⟩ := total gu (typed gy h).1
      exact (same z v r kr kz h) ▸ kz
  have li : lim i := ⟨zi,si⟩
  have gx := (limitDiagramRow tw vi li x).mp cx
  obtain ⟨y,gy,ey⟩ := tagPickGraph (U := U) (T := T) (L := L) (C := C) (i := i)
    (B := fun _ => True) H true gx.1
    (fun k ⟨j,t⟩ => ⟨j,fun u => ⟨fun h => ladderRankUnique lad h t,fun e => e.symm ▸ t⟩⟩)
    (fun k j x kj kx => ⟨ih j (ladderRankBelow lad kj),gx.2 k j x kj kx⟩)
    (fun _ _ _ _ _ _ _ => trivial)
  have sound (k j u v : V) (kj : rel L i k j) (kx : val x k u) (ky : val y k v) :
      BoundedTag U T j u v := by
    obtain ⟨_,j',u',t,kx',tag'⟩ := (ey k v).mp ky
    have je := ladderRankUnique lad t kj
    have ue := unique gx.1 kx' kx
    subst j'
    subst u'
    exact tag'
  have cy := (limitDiagramRow tw vi li y).mpr ⟨gy,fun k j v kj ky => by
    obtain ⟨u,kx⟩ := total gx.1 (show LadderDomain L i k from ⟨j,kj⟩)
    exact (tag.types j u v (sound k j u v kj kx ky)).2.2⟩
  have hy := (tag.eq i x y vi cx cy).mpr ((limTagEq li).mpr sound)
  refine ⟨y,fun u => ⟨?_,fun e => e.symm ▸ hy⟩⟩
  intro hu
  have cu := (tag.types i x u hu).2.2
  have gu := (limitDiagramRow tw vi li u).mp cu
  have hU := (limTagEq li).mp ((tag.eq i x u vi cx cu).mp hu)
  apply graphValUnique H gu.1 gy
  intro k v
  have same (j z z' r : V) (kj : rel L i k j) (kx : val x k r)
      (ku : val u k z) (ky : val y k z') : z = z' :=
    tagUnique (ih j (ladderRankBelow lad kj)) (gx.2 k j r kj kx)
      (hU k j r z kj kx ku) (sound k j r z' kj kx ky)
  constructor
  · intro h
    obtain ⟨j,kj⟩ := (typed gu.1 h).1
    obtain ⟨r,kr⟩ := total gx.1 (show LadderDomain L i k from ⟨j,kj⟩)
    obtain ⟨z,kz⟩ := total gy (show LadderDomain L i k from ⟨j,kj⟩)
    exact (same j v z r kj kr h kz).symm ▸ kz
  · intro h
    obtain ⟨j,kj⟩ := (typed gy h).1
    obtain ⟨r,kr⟩ := total gx.1 (show LadderDomain L i k from ⟨j,kj⟩)
    obtain ⟨z,kz⟩ := total gu.1 (show LadderDomain L i k from ⟨j,kj⟩)
    exact (same j z v r kj kr kz h) ▸ kz

theorem tagTotal (H : ZF V) {w a L C E Q b U T z : V}
    (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (vz : void z) (gb : graph b (row C z) (row C z)) (tag : TagTable a C L b U T) :
    ∀ i, le i a → TagTotalAt C U T i := by
  obtain ⟨A,hA⟩ := adjunction H a a
  obtain ⟨B,hB⟩ := sep H A (fun i => ¬ TagTotalAt C U T i)
    (.imp (tagTotalF 1 2 3 0) .bot) (push C (push U fun _ => T))
    (by intro; simp only [sat,tagTotalS,push,Not])
  intro i ia
  apply Classical.byContradiction
  intro h
  obtain ⟨j,jB,m⟩ := H.2.1 B (fun v => v i ((hB i).mpr ⟨(hA i).mpr ia,h⟩))
  obtain ⟨jA,bad⟩ := (hB j).mp jB
  have ja := (hA j).mp jA
  apply bad
  exact tagStepTotal H tw lad ja vz gb tag (fun k kj => Classical.byContradiction fun no =>
    m k kj ((hB k).mpr ⟨(hA k).mpr (.inl (subOfLe ha ja k kj)),no⟩))

end IU4102.Native
