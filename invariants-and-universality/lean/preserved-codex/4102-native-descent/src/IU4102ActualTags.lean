import IU4102TagReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def Bits (b : V) : Prop := void b ∨ ∃ z, void z ∧ succ z b

theorem binaryCarrier (H : ZF V) {z o B : V} (hz : void z) (s : succ z o)
    (hB : two B z o) : ∀ d, d ∈ B ↔ Bits d := by
  intro d
  refine (hB d).trans ⟨?_,?_⟩
  · rintro (e|e)
    · exact .inl (e.symm ▸ hz)
    · exact .inr ⟨z,hz,e.symm ▸ s⟩
  · rintro (h|⟨z',h',s'⟩)
    · exact .inl (ext H fun x => ⟨fun hx => (h x hx).elim,fun hx => (hz x hx).elim⟩)
    · have e : z' = z := ext H fun x => ⟨fun hx => (h' x hx).elim,fun hx => (hz x hx).elim⟩
      subst z'
      exact .inr (succEq H s' s)

theorem zeroCode {w a L C E Q z x : V} (t : tower w a L C E Q)
    (za : le z a) (hz : void z) : row C z x ↔ graph x (el w) Bits := by
  refine ((t.2.2.2 z za).1 x).trans ⟨?_,fun h => .inl ⟨hz,h⟩⟩
  rintro (e|⟨j,h,_⟩|e)
  · exact e.2
  · exact (hz j ((h j).mpr (.inr rfl))).elim
  · exact (e.1.1 hz).elim

def BaseTagged (w I bit x y : V) : Prop :=
  fam y (el w) ∧ ∀ n u, val y n u ↔ n ∈ w ∧ PaddedEntry w w x I bit n u

def baseTaggedF (w I bit x y : Nat) : F :=
  both (rankFamF w y) (.all (.all (iffF (valF (y+2) 1 0)
    (both (.mem 1 (w+2)) (paddedEntryF (w+2) (w+2) (x+2) (I+2) (bit+2) 1 0)))))

theorem baseTaggedS (s : Nat → V) (w I bit x y : Nat) :
    sat (baseTaggedF w I bit x y) s ↔ BaseTagged (s w) (s I) (s bit) (s x) (s y) := by
  simp only [baseTaggedF,BaseTagged,andS,rankFamS,sat,iffS,valS,paddedEntryS,push]

theorem binaryTagGraph (H : ZF V) {w a L C E Q z I bit : V}
    (hw : omega w) (t : tower w a L C E Q) (zz : le z a) (hz : void z)
    (gi : graph I Bits Bits) (bit' : Bits bit) :
    ∃ b, graph b (row C z) (row C z) ∧ ∀ x y, val b x y ↔ row C z x ∧ BaseTagged w I bit x y := by
  have tagUnique (x : V) (cx : row C z x) :
      ∃ y, row C z y ∧ ∀ u, BaseTagged w I bit x u ↔ u = y := by
    obtain ⟨y,gy,ey⟩ := paddedGraph (S := w) H hw ((zeroCode t zz hz).mp cx) gi bit'
    have tagY : BaseTagged w I bit x y := ⟨retype gy (fun _ _ _ => trivial),ey⟩
    exact ⟨y,(zeroCode t zz hz).mpr gy,fun u =>
      ⟨fun h => graphValUnique H h.1 tagY.1 fun n v => (h.2 n v).trans (ey n v).symm,
        fun e => e.symm ▸ tagY⟩⟩
  exact makeGraph (A := row C z) (B := row C z) H (rowSet t.1 zz) (BaseTagged w I bit)
    (ex (both (pairF 1 2 0) (baseTaggedF 3 4 5 2 0)))
    (push w (push I fun _ => bit)) (by intros; simp only [exS,andS,pairS,baseTaggedS,push])
    (by
      intro x y cx hy
      obtain ⟨u,cu,e⟩ := tagUnique x cx
      exact ((e y).mp hy).symm ▸ cu)
    (by
      intro x hx
      obtain ⟨y,_,e⟩ := tagUnique x hx
      exact ⟨y,e⟩)

theorem baseTaggedEq (H : ZF V) {w I bit bit' x y u v : V}
    (hw : omega w) (gx : graph x (el w) Bits) (gy : graph y (el w) Bits)
    (idI : ∀ x y, val I x y ↔ Bits x ∧ y = x)
    (tx : BaseTagged w I bit x u) (ty : BaseTagged w I bit' y v) :
    u = v ↔ x = y ∧ bit = bit' := by
  have entries {r f flag k n s : V} (gr : graph r (el w) Bits) (h : BaseTagged w I flag r f)
      (kw : k ∈ w) (nw : n ∈ w) (kn : succ k n) :
      val f n s ↔ val r k s := by
    refine (h.2 n s).trans ⟨?_,?_⟩
    · rintro ⟨_,⟨vn,_⟩|⟨j,jw,sj,h'⟩⟩
      · exact (vn k ((kn k).mpr (.inr rfl))).elim
      · have e := succUniq H sj kn
        subst j
        rcases h' with ⟨no,_⟩|⟨_,x,kx,ix⟩
        · exact (no jw).elim
        · exact ((idI x s).mp ix).2.symm ▸ kx
    · intro h'
      exact ⟨nw,.inr ⟨k,kw,kn,.inr ⟨kw,s,h',
        (idI s s).mpr ⟨(typed gr h').2,rfl⟩⟩⟩⟩
  constructor
  · intro e
    have rb : bit = bit' := by
      obtain ⟨z,zw,zv⟩ := hw.1.1
      exact unique ty.1 (e ▸ (tx.2 z bit).mpr ⟨zw,.inl ⟨zv,rfl⟩⟩)
        ((ty.2 z bit').mpr ⟨zw,.inl ⟨zv,rfl⟩⟩)
    refine ⟨graphValUnique H gx gy ?_,rb⟩
    intro k r
    constructor
    · intro h
      have kw := (typed gx h).1
      obtain ⟨n,nw,kn⟩ := hw.1.2 k kw
      exact (entries gy ty kw nw kn).mp (e ▸ (entries gx tx kw nw kn).mpr h)
    · intro h
      have kw := (typed gy h).1
      obtain ⟨n,nw,kn⟩ := hw.1.2 k kw
      exact (entries gx tx kw nw kn).mp (e.symm ▸ (entries gy ty kw nw kn).mpr h)
  · rintro ⟨rfl,rfl⟩
    exact graphValUnique H tx.1 ty.1 fun n r => (tx.2 n r).trans (ty.2 n r).symm

theorem extractTagGraph (H : ZF V) {a C L b U T j : V}
    (d : internal (row C j)) (tt : TagTable a C L b U T)
    (all : TagTotalAt C U T j) :
    ∃ g, graph g (row C j) (row C j) ∧
      ∀ x y, val g x y ↔ BoundedTag U T j x y := by
  obtain ⟨g,hg,e⟩ := makeGraph (A := row C j) (B := row C j) H d (BoundedTag U T j)
    (ex (both (pairF 1 2 0) (boundedTagF 3 4 5 2 0)))
    (push U (push T fun _ => j)) (by intros; simp only [exS,andS,pairS,boundedTagS,push])
    (fun x y _ h => (tt.types j x y h).2.2) all
  exact ⟨g,hg,fun x y => (e x y).trans (and_iff_right_of_imp fun h => (tt.types j x y h).2.1)⟩

/-- Exact separated binary tags on literal tower codes. -/
structure BinaryRankTags (C E j g h : V) : Prop where
  first : graph g (row C j) (row C j)
  second : graph h (row C j) (row C j)
  firstEq : ∀ x y u v, val g x u → val g y v → (rel E j u v ↔ rel E j x y)
  secondEq : ∀ x y u v, val h x u → val h y v → (rel E j u v ↔ rel E j x y)
  apart : ∀ x y u v, val g x u → val h y v → ¬ rel E j u v

/-- Two literal binary-prefix embeddings at every internal code rank,
lifted by the checked bounded causal model evaluator. -/
theorem actualBinaryTags (H : ZF V) {w a L C E Q : V}
    (hw : omega w) (ha : ord a) (t : tower w a L C E Q) (lad : ladder w a L) :
    ∀ j, le j a → ∃ g h, BinaryRankTags C E j g h := by
  obtain ⟨z,zw,hz⟩ := hw.1.1
  obtain ⟨o,_,ho⟩ := hw.1.2 z zw
  have zo : z ≠ o := fun h => hz z (h.symm ▸ (ho z).mpr (.inr rfl))
  have za : le z a := by
    by_cases h : void a
    · exact .inr (ext H fun x => ⟨fun h' => (hz x h').elim,fun h' => (h x h').elim⟩)
    · exact .inl (emptyBelow H hz ha h)
  obtain ⟨B,hB⟩ := H.2.2.2.1 z o
  have internalB : internal (Bits : V → Prop) := ⟨B,binaryCarrier H hz ho hB⟩
  obtain ⟨I,gi,ei⟩ := idGraph H internalB (fun _ h => h)
  obtain ⟨b,hb,eb⟩ := binaryTagGraph H hw t za hz gi (.inl hz)
  obtain ⟨b',hb',eb'⟩ := binaryTagGraph H hw t za hz gi (.inr ⟨z,hz,ho⟩)
  obtain ⟨U,T,tu⟩ := buildTagTable (b := b) (C := C) H ha lad
  obtain ⟨W,S,tw⟩ := buildTagTable (b := b') (C := C) H ha lad
  have preserves0 : ∀ j, le j a → TagReflectAt E U T U T j true :=
    tagReflect H hw ha t lad hz true tu tu (fun x y u v xu yv => by
      obtain ⟨cx,tx⟩ := (eb x u).mp xu
      obtain ⟨cy,ty⟩ := (eb y v).mp yv
      exact (baseTaggedEq H hw ((zeroCode t za hz).mp cx) ((zeroCode t za hz).mp cy) ei tx ty).trans
        ⟨fun h => ⟨h.1,rfl⟩,fun h => ⟨h.1,rfl⟩⟩)
  have preserves : ∀ j, le j a → TagReflectAt E W S W S j true :=
    tagReflect H hw ha t lad hz true tw tw (fun x y u v xu yv => by
      obtain ⟨cx,tx⟩ := (eb' x u).mp xu
      obtain ⟨cy,ty⟩ := (eb' y v).mp yv
      exact (baseTaggedEq H hw ((zeroCode t za hz).mp cx) ((zeroCode t za hz).mp cy) ei tx ty).trans
        ⟨fun h => ⟨h.1,rfl⟩,fun h => ⟨h.1,rfl⟩⟩)
  have disjoint : ∀ j, le j a → TagReflectAt E U T W S j false :=
    tagReflect H hw ha t lad hz false tu tw (fun x y u v xu yv => by
      obtain ⟨cx,tx⟩ := (eb x u).mp xu
      obtain ⟨cy,ty⟩ := (eb' y v).mp yv
      exact (baseTaggedEq H hw ((zeroCode t za hz).mp cx) ((zeroCode t za hz).mp cy) ei tx ty).trans
        ⟨fun h => (zo h.2).elim,fun h => (Bool.false_ne_true h.2).elim⟩)
  intro j ja
  have d := rowSet t.1 ja
  obtain ⟨g,gg,eg⟩ := extractTagGraph H d tu (tagTotal H ha t lad hz hb tu j ja)
  obtain ⟨h,gh,eh⟩ := extractTagGraph H d tw (tagTotal H ha t lad hz hb' tw j ja)
  refine ⟨g,h,⟨gg,gh,?_,?_,?_⟩⟩
  · intro x y u v xu yv
    exact (preserves0 j ja x y u v ((eg x u).mp xu) ((eg y v).mp yv)).trans
      ⟨And.left,fun e => ⟨e,rfl⟩⟩
  · intro x y u v xu yv
    exact (preserves j ja x y u v ((eh x u).mp xu) ((eh y v).mp yv)).trans
      ⟨And.left,fun e => ⟨e,rfl⟩⟩
  · intro x y u v xu yv e
    exact Bool.false_ne_true (((disjoint j ja x y u v ((eg x u).mp xu) ((eh y v).mp yv)).mp e).2)

/-- Concrete separating tags with a reserved out-of-range marker. -/
theorem actualReservedTags (H : ZF V) {w a L C E Q : V}
    (hw : omega w) (ha : ord a) (t : tower w a L C E Q) (lad : ladder w a L) :
    ∀ j, le j a → ∃ g z, ReservedTag C E j g z := by
  intro j ja
  obtain ⟨g,h,tag⟩ := actualBinaryTags H hw ha t lad j ja
  obtain ⟨x,cx⟩ := towerOccupied H hw ha lad t j ja
  obtain ⟨z,hz⟩ := total tag.first cx
  exact ⟨h,z,⟨tag.second,(typed tag.first hz).2,tag.secondEq,
    fun y u hu => tag.apart x y z u hz hu⟩⟩

end IU4102.Native
