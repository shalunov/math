import IU4102TowerUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- A checked same-rank code embedding with a reserved out-of-range marker.
The readout is evaluated on the frozen tower relation, not code equality. -/
structure ReservedTag (C E j t z : V) : Prop where
  graph : graph t (row C j) (row C j)
  reserved : row C j z
  exactKer : ∀ x y u v, val t x u → val t y v → (rel E j u v ↔ rel E j x y)
  outside : ∀ x u, val t x u → ¬ rel E j z u

def PaddedEntry (w S g t z n y : V) : Prop :=
  (void n ∧ y = z) ∨ ∃ k, k ∈ w ∧ succ k n ∧
    ((k ∉ S ∧ y = z) ∨ (k ∈ S ∧ ∃ x, val g k x ∧ val t x y))

def paddedEntryF (w S g t z n y : Nat) : F :=
  alt (both (voidF n) (.eq y z)) <| ex <|
  both (.mem 0 (w+1)) <| both (succF 0 (n+1)) <|
  alt (both (.imp (.mem 0 (S+1)) .bot) (.eq (y+1) (z+1)))
    (both (.mem 0 (S+1)) (ex (both (valF (g+2) 1 0) (valF (t+2) 0 (y+2)))))

theorem paddedEntryS (v : Nat → V) (w S g t z n y : Nat) :
    sat (paddedEntryF w S g t z n y) v ↔ PaddedEntry (v w) (v S) (v g) (v t) (v z) (v n) (v y) := by
  simp only [paddedEntryF,PaddedEntry,orS,andS,voidS,sat,exS,succS,valS,push,Not]

theorem sameEntry (H : ZF V) {w S g t z n y y' : V} {A : V → Prop}
    (gg : graph g (el w) A) (gt : graph t A A)
    (hy : PaddedEntry w S g t z n y) (hy' : PaddedEntry w S g t z n y') : y = y' := by
  rcases hy with ⟨vn,e⟩|⟨k,_,sk,h⟩
  · rcases hy' with ⟨_,e'⟩|⟨j,_,sj,_⟩
    · exact e.trans e'.symm
    · exact (vn j ((sj j).mpr (.inr rfl))).elim
  · rcases hy' with ⟨vn,_⟩|⟨j,_,sj,h'⟩
    · exact (vn k ((sk k).mpr (.inr rfl))).elim
    · have ek := succUniq H sk sj
      subst j
      rcases h with ⟨out,e⟩|⟨mem,x,gx,xy⟩ <;> rcases h' with ⟨out',e'⟩|⟨mem',x',gx',xy'⟩
      · exact e.trans e'.symm
      · exact (out mem').elim
      · exact (out' mem).elim
      · have e := unique gg gx gx'
        subst x'
        exact unique gt xy xy'

theorem paddedGraph (H : ZF V) {w S g t z : V} {A : V → Prop}
    (hw : omega w) (gg : graph g (el w) A) (gt : graph t A A) (hz : A z) :
    ∃ f, graph f (el w) A ∧ ∀ n y, val f n y ↔ n ∈ w ∧ PaddedEntry w S g t z n y := by
  exact makeGraph (A := el w) (B := A) H ⟨w,fun _ => Iff.rfl⟩ (PaddedEntry w S g t z)
    (ex (both (pairF 1 2 0) (paddedEntryF 3 4 5 6 7 2 0)))
    (push w (push S (push g (push t fun _ => z)))) (by intros; simp only [exS,andS,pairS,paddedEntryS,push])
    (by
      intro n y _ h
      rcases h with ⟨_,h⟩|⟨k,_,_,⟨_,h⟩|⟨_,x,_,v⟩⟩
      · exact h.symm ▸ hz
      · exact h.symm ▸ hz
      · exact (typed gt v).2)
    (by
      intro n nw
      have e : ∃ y, PaddedEntry w S g t z n y := by
        rcases natCases H hw n nw with vn|⟨k,kw,sk⟩
        · exact ⟨z,.inl ⟨vn,rfl⟩⟩
        · by_cases hs : k ∈ S
          · obtain ⟨x,kx⟩ := total gg kw
            obtain ⟨y,xy⟩ := total gt (typed gg kx).2
            exact ⟨y,.inr ⟨k,kw,sk,.inr ⟨hs,x,kx,xy⟩⟩⟩
          · exact ⟨z,.inr ⟨k,kw,sk,.inl ⟨hs,rfl⟩⟩⟩
      obtain ⟨y,hy⟩ := e
      exact ⟨y,fun u => ⟨fun hu => sameEntry H gg gt hu hy,fun e => e.symm ▸ hy⟩⟩)

theorem paddedMatch (H : ZF V) {w a L C E Q j S T g h t z f f' : V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (ja : le j a) (sS : sub S w) (sT : sub T w)
    (tag : ReservedTag C E j t z)
    (gg : graph g (el w) (row C j)) (gh : graph h (el w) (row C j))
    (ef : ∀ n y, val f n y ↔ n ∈ w ∧ PaddedEntry w S g t z n y)
    (ef' : ∀ n y, val f' n y ↔ n ∈ w ∧ PaddedEntry w T h t z n y) :
    hit E j f f' ↔ SelectedMatch E j S T g h := by
  have eq := towerEquiv H tw lad ha ja
  constructor
  · intro m k x sk kx
    have kw := sS k sk
    obtain ⟨n,nw,kn⟩ := hw.1.2 k kw
    obtain ⟨u,xu⟩ := total tag.graph (typed gg kx).2
    have fu := (ef n u).mpr ⟨nw,.inr ⟨k,kw,kn,.inr ⟨sk,x,kx,xu⟩⟩⟩
    obtain ⟨r,v,rv,uv⟩ := m n u fu
    rcases ((ef' r v).mp rv).2 with ⟨_,v0⟩|⟨l,_,_,⟨_,v0⟩|⟨lt,y,ly,yv⟩⟩
    · exact (tag.outside x u xu (v0 ▸ eq.2.1 u v uv)).elim
    · exact (tag.outside x u xu (v0 ▸ eq.2.1 u v uv)).elim
    · exact ⟨l,y,lt,ly,(tag.exactKer x y u v xu yv).mp uv⟩
  · intro m n u nu
    have pad (e : u = z) : ∃ r v, val f' r v ∧ rel E j u v := by
      obtain ⟨r,rw,vr⟩ := hw.1.1
      exact ⟨r,z,(ef' r z).mpr ⟨rw,.inl ⟨vr,rfl⟩⟩,e.symm ▸ eq.1 z tag.reserved⟩
    rcases ((ef n u).mp nu).2 with ⟨_,e⟩|⟨k,_,_,⟨_,e⟩|⟨ks,x,kx,xu⟩⟩
    · exact pad e
    · exact pad e
    · obtain ⟨l,y,lt,ly,xy⟩ := m k x ks kx
      obtain ⟨r,rw,lr⟩ := hw.1.2 l (sT l lt)
      obtain ⟨v,yv⟩ := total tag.graph (typed gh ly).2
      exact ⟨r,v,(ef' r v).mpr ⟨rw,.inr ⟨l,sT l lt,lr,.inr ⟨lt,y,ly,yv⟩⟩⟩,
        (tag.exactKer x y u v xu yv).mpr xy⟩

/-- The actual code in C_(j+1) for a possibly empty binary-selected row.
The padding marker is always present at zero; the other positions are
the real selected entries. Repetitions have precisely the printed semantics. -/
theorem codeSelectedSuccessor (H : ZF V) {w a L C E Q i j S T g h t z : V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (s : succ j i) (sS : sub S w) (sT : sub T w)
    (tag : ReservedTag C E j t z)
    (gg : graph g (el w) (row C j)) (gh : graph h (el w) (row C j)) :
    ∃ f f', row C i f ∧ row C i f' ∧
      (∀ n y, val f n y ↔ n ∈ w ∧ PaddedEntry w S g t z n y) ∧
      (∀ n y, val f' n y ↔ n ∈ w ∧ PaddedEntry w T h t z n y) ∧
      (rel E i f f' ↔ SelectedMatch E j S T g h ∧ SelectedMatch E j T S h g) := by
  have ji := (s j).mpr (.inr rfl)
  have ja : le j a := .inl (subOfLe ha ia j ji)
  obtain ⟨f,gf,ef⟩ := paddedGraph (S := S) H hw gg tag.graph tag.reserved
  obtain ⟨f',gf',ef'⟩ := paddedGraph (S := T) H hw gh tag.graph tag.reserved
  have cf := (successorDiagramRow H tw ia s f).mpr gf
  have cf' := (successorDiagramRow H tw ia s f').mpr gf'
  refine ⟨f,f',cf,cf',ef,ef',?_⟩
  have exactF := paddedMatch H hw ha tw lad ja sS sT tag gg gh ef ef'
  have exactR := paddedMatch H hw ha tw lad ja sT sS tag gh gg ef' ef
  constructor
  · intro h'
    rcases ((relSame H tw ia).mp h').2.2 with e|⟨k,s',m,n⟩|e
    · exact (e.1 j ji).elim
    · have k' := succUniq H s' s
      subst k
      exact ⟨exactF.mp m,exactR.mp n⟩
    · exact (e.1.2 ⟨j,s⟩).elim
  · intro h'
    exact (relSame H tw ia).mpr
      ⟨cf,cf',.inr (.inl ⟨j,s,exactF.mpr h'.1,exactR.mpr h'.2⟩)⟩

end IU4102.Native
