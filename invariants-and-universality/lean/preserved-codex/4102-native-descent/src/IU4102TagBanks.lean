import IU4102CodeLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TagRowReader (C U T i g : V) : Prop :=
  graph g (row C i) (row C i) ∧ ∀ x y, val g x y ↔ BoundedTag U T i x y

def tagRowReaderF (C U T i g : Nat) : F :=
  both (codeMapF C i i g) (.all (.all (iffF (valF (g+2) 1 0) (boundedTagF (U+2) (T+2) (i+2) 1 0))))

theorem tagRowReaderS (s : Nat → V) (C U T i g : Nat) :
    sat (tagRowReaderF C U T i g) s ↔ TagRowReader (s C) (s U) (s T) (s i) (s g) := by
  simp only [tagRowReaderF,TagRowReader,andS,codeMapS,sat,iffS,valS,boundedTagS,push]

theorem tagRowReaderBank (H : ZF V) {a C L b U T : V}
    (c : fam C (fun i => le i a)) (tt : TagTable a C L b U T)
    (totalTags : ∀ i, le i a → TagTotalAt C U T i) :
    ∃ G, fam G (fun i => le i a) ∧ ∀ i g, val G i g ↔ le i a ∧ TagRowReader C U T i g := by
  obtain ⟨D,d⟩ := adjunction H a a
  refine makeGraph H ⟨D,d⟩ (TagRowReader C U T)
    (ex (both (pairF 1 2 0) (tagRowReaderF 3 4 5 2 0))) (push C (push U fun _ => T))
    (by intros; simp only [exS,andS,pairS,tagRowReaderS,push])
    (fun _ _ _ _ => trivial) ?_
  intro i ia
  obtain ⟨g,hg,eg⟩ := extractTagGraph H (rowSet c ia) tt (totalTags i ia)
  exact ⟨g,fun y => ⟨fun e => graphValUnique H e.1 hg
    (fun x z => (e.2 x z).trans (eg x z).symm),fun e => e.symm ▸ ⟨hg,eg⟩⟩⟩

/-- Both exact tagged row readers are assembled as two internal graphs
over all allowed heights. No family of choices from pointwise existential
tag constructions is used. -/
theorem actualBinaryTagBanks (H : ZF V) {w a L C E Q : V}
    (hw : omega w) (ha : ord a) (t : tower w a L C E Q) (lad : ladder w a L) :
    ∃ G K, fam G (fun i => le i a) ∧ fam K (fun i => le i a) ∧
      ∀ i g k, val G i g → val K i k → BinaryRankTags C E i g k := by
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
  obtain ⟨G,hG,eG⟩ := tagRowReaderBank H t.1 tu (tagTotal H ha t lad hz hb tu)
  obtain ⟨K,hK,eK⟩ := tagRowReaderBank H t.1 tw (tagTotal H ha t lad hz hb' tw)
  refine ⟨G,K,hG,hK,?_⟩
  intro j g h gg hh
  obtain ⟨ja,rg,eg⟩ := (eG j g).mp gg
  obtain ⟨_,rh,eh⟩ := (eK j h).mp hh
  refine ⟨rg,rh,?_,?_,?_⟩
  · intro x y u v xu yv
    exact (preserves0 j ja x y u v ((eg x u).mp xu) ((eg y v).mp yv)).trans
      ⟨And.left,fun e => ⟨e,rfl⟩⟩
  · intro x y u v xu yv
    exact (preserves j ja x y u v ((eh x u).mp xu) ((eh y v).mp yv)).trans
      ⟨And.left,fun e => ⟨e,rfl⟩⟩
  · intro x y u v xu yv e
    exact Bool.false_ne_true (((disjoint j ja x y u v ((eg x u).mp xu) ((eh y v).mp yv)).mp e).2)

end IU4102.Native
