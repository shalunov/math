import IU4102ActualTags
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ParentEq (E j : V) : Option V → Option V → Prop
  | none, none => True
  | some x, some y => rel E j x y
  | _, _ => False

def ParentIn (C j : V) : Option V → Prop
  | none => True
  | some x => row C j x

/-- An edge uses the first tag. A child parent uses second ∘ first; the
root sentinel uses second ∘ second on one fixed occupied code. -/
inductive ParentMarker (g h d : V) : Option V → V → Prop where
  | root {x m : V} : val h d x → val h x m → ParentMarker g h d none m
  | child {p x m : V} : val g p x → val h x m → ParentMarker g h d (some p) m

theorem parentMarkerExists {C E j g h d : V} {p : Option V}
    (tag : BinaryRankTags C E j g h) (cd : row C j d) (cp : ParentIn C j p) :
    ∃ m, ParentMarker g h d p m ∧ row C j m := by
  cases p with
  | none =>
    obtain ⟨s,ds⟩ := total tag.second cd
    obtain ⟨m,sm⟩ := total tag.second (typed tag.second ds).2
    exact ⟨m,.root ds sm,(typed tag.second sm).2⟩
  | some p =>
    obtain ⟨s,ps⟩ := total tag.first (show row C j p from cp)
    obtain ⟨m,sm⟩ := total tag.second (typed tag.first ps).2
    exact ⟨m,.child ps sm,(typed tag.second sm).2⟩

theorem markerApart {C E j g h d x u m : V} {p : Option V}
    (tag : BinaryRankTags C E j g h) (u' : val g x u) (hm : ParentMarker g h d p m) :
    ¬ rel E j u m := by
  cases hm with
  | root _ sm => exact tag.apart _ _ _ _ u' sm
  | child _ sm => exact tag.apart _ _ _ _ u' sm

theorem parentMarkerEq {C E j g h d m m' : V} {p q : Option V}
    (tag : BinaryRankTags C E j g h)
    (rf : ∀ x, row C j x → rel E j x x)
    (sy : ∀ x y, rel E j x y → rel E j y x)
    (hm : ParentMarker g h d p m) (hm' : ParentMarker g h d q m') :
    rel E j m m' ↔ ParentEq E j p q := by
  cases hm with
  | root ds sm =>
    cases hm' with
    | root dt tm =>
      have e := unique tag.second ds dt
      cases e
      exact ⟨fun _ => trivial,fun _ => (tag.secondEq _ _ _ _ sm tm).mpr
        (rf _ (typed tag.second ds).2)⟩
    | child yt tm =>
      exact ⟨fun h' => tag.apart _ _ _ _ yt ds
        (sy _ _ ((tag.secondEq _ _ _ _ sm tm).mp h')),False.elim⟩
  | child xs sm =>
    cases hm' with
    | root dt tm =>
      exact ⟨fun h' => tag.apart _ _ _ _ xs dt
        ((tag.secondEq _ _ _ _ sm tm).mp h'),False.elim⟩
    | child yt tm =>
      exact (tag.secondEq _ _ _ _ sm tm).trans (tag.firstEq _ _ _ _ xs yt)

theorem paddedMarkerHit {w C E j S T g h t m m' f f' : V}
    (hw : omega w) (sS : sub S w) (sT : sub T w)
    (gt : graph t (row C j) (row C j))
    (gg : graph g (el w) (row C j)) (gh : graph h (el w) (row C j))
    (sy : ∀ x y, rel E j x y → rel E j y x)
    (exactT : ∀ x y u v, val t x u → val t y v → (rel E j u v ↔ rel E j x y))
    (outside : ∀ x u, val t x u → ¬ rel E j u m)
    (outside' : ∀ x u, val t x u → ¬ rel E j u m')
    (ef : ∀ n y, val f n y ↔ n ∈ w ∧ PaddedEntry w S g t m n y)
    (ef' : ∀ n y, val f' n y ↔ n ∈ w ∧ PaddedEntry w T h t m' n y) :
    hit E j f f' ↔ SelectedMatch E j S T g h ∧ rel E j m m' := by
  obtain ⟨n0,nw,nv⟩ := hw.1.1
  constructor
  · intro z
    have mk : rel E j m m' := by
      obtain ⟨r,y,ry,my⟩ := z n0 m ((ef n0 m).mpr ⟨nw,.inl ⟨nv,rfl⟩⟩)
      rcases ((ef' r y).mp ry).2 with ⟨_,h'⟩|⟨_,_,_,⟨_,h'⟩|⟨_,x,_,xy⟩⟩
      · exact h' ▸ my
      · exact h' ▸ my
      · exact (outside x y xy (sy m y my)).elim
    refine ⟨?_,mk⟩
    intro k x sk kx
    have kw := sS k sk
    obtain ⟨n,nw',kn⟩ := hw.1.2 k kw
    obtain ⟨u,xu⟩ := total gt (typed gg kx).2
    obtain ⟨r,v,rv,uv⟩ := z n u ((ef n u).mpr ⟨nw',.inr ⟨k,kw,kn,.inr ⟨sk,x,kx,xu⟩⟩⟩)
    rcases ((ef' r v).mp rv).2 with ⟨_,v0⟩|⟨l,_,_,⟨_,v0⟩|⟨lt,y,ly,yv⟩⟩
    · exact (outside' x u xu (v0 ▸ uv)).elim
    · exact (outside' x u xu (v0 ▸ uv)).elim
    · exact ⟨l,y,lt,ly,(exactT x y u v xu yv).mp uv⟩
  · rintro ⟨k,mm'⟩ n u nu
    have pad (e : u = m) : ∃ r v, val f' r v ∧ rel E j u v :=
      ⟨n0,m',(ef' n0 m').mpr ⟨nw,.inl ⟨nv,rfl⟩⟩,e.symm ▸ mm'⟩
    rcases ((ef n u).mp nu).2 with ⟨_,e⟩|⟨r,_,_,⟨_,e⟩|⟨rs,x,rx,xu⟩⟩
    · exact pad e
    · exact pad e
    · obtain ⟨l,y,lt,ly,xy⟩ := k r x rs rx
      obtain ⟨n',nw',ln⟩ := hw.1.2 l (sT l lt)
      obtain ⟨v,yv⟩ := total gt (typed gh ly).2
      exact ⟨n',v,(ef' n' v).mpr ⟨nw',.inr ⟨l,sT l lt,ln,.inr ⟨lt,y,ly,yv⟩⟩⟩,
        (exactT x y u v xu yv).mpr xy⟩

/-- Literal addressed-row encoding in the actual successor tower, with
empty rows, repeated values, and a root or a genuine typed parent value.
The preceding parent value is expressed at rank j; a separate earlier-rank
coding map is required when the raw address parent lies below j. -/
theorem codeAddressedSuccessor (H : ZF V) {w a L C E Q i j S T g h : V} {p q : Option V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (s : succ j i) (sS : sub S w) (sT : sub T w)
    (gg : graph g (el w) (row C j)) (gh : graph h (el w) (row C j))
    (cp : ParentIn C j p) (cq : ParentIn C j q) :
    ∃ f f', row C i f ∧ row C i f' ∧
      (rel E i f f' ↔ SelectedMatch E j S T g h ∧ SelectedMatch E j T S h g ∧ ParentEq E j p q) := by
  have ji := (s j).mpr (.inr rfl)
  have ja : le j a := .inl (subOfLe ha ia j ji)
  have eq := towerEquiv H tw lad ha ja
  obtain ⟨edge,pTag,tag⟩ := actualBinaryTags H hw ha tw lad j ja
  obtain ⟨d,cd⟩ := towerOccupied H hw ha lad tw j ja
  obtain ⟨m,hm,cm⟩ := parentMarkerExists tag cd cp
  obtain ⟨m',hm',cm'⟩ := parentMarkerExists tag cd cq
  obtain ⟨f,gf,ef⟩ := paddedGraph (S := S) H hw gg tag.first cm
  obtain ⟨f',gf',ef'⟩ := paddedGraph (S := T) H hw gh tag.first cm'
  have hit1 := paddedMarkerHit hw sS sT tag.first gg gh eq.2.1 tag.firstEq
    (fun _ _ h => markerApart tag h hm) (fun _ _ h => markerApart tag h hm') ef ef'
  have hit2 := paddedMarkerHit hw sT sS tag.first gh gg eq.2.1 tag.firstEq
    (fun _ _ h => markerApart tag h hm') (fun _ _ h => markerApart tag h hm) ef' ef
  have me := parentMarkerEq tag eq.1 eq.2.1 hm hm'
  have cf := (successorDiagramRow H tw ia s f).mpr gf
  have cf' := (successorDiagramRow H tw ia s f').mpr gf'
  refine ⟨f,f',cf,cf',?_⟩
  constructor
  · intro h'
    rcases ((relSame H tw ia).mp h').2.2 with e|⟨k,s',r,t⟩|e
    · exact (e.1 j ji).elim
    · have ek := succUniq H s' s
      subst k
      exact ⟨(hit1.mp r).1,(hit2.mp t).1,me.mp (hit1.mp r).2⟩
    · exact (e.1.2 ⟨j,s⟩).elim
  · rintro ⟨r,t,e⟩
    have mm' := me.mpr e
    exact (relSame H tw ia).mpr ⟨cf,cf',.inr (.inl ⟨j,s,
      hit1.mpr ⟨r,mm'⟩,hit2.mpr ⟨t,eq.2.1 m m' mm'⟩⟩)⟩

end IU4102.Native
