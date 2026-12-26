import ICHistory

/-! Finite cardinal arithmetic. All bijections and injections here are
elements of the membership structure, including in nonstandard models. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p t r s : V} {X Y Z : V → Prop}
def members (a : V) := fun x => e x a
def named (X : V → Prop) := ∃ a, ∀ x, e x a ↔ X x
def bij (f : V) (X Y : V → Prop) := inj f X Y ∧ ∀ y, Y y → ∃ x, G f x y
def equip (X Y : V → Prop) := ∃ f, bij f X Y
def size (w : V) (X : V → Prop) (n : V) := N w n ∧ equip X (members n)
def joinTag (z w : V) (X Y : V → Prop) (p : V) :=
  ∃ t, (op z t p ∧ X t) ∨ (op w t p ∧ Y t)

theorem named.ofSet (a : V) : named (members a) := ⟨a,fun _ => Iff.rfl⟩

namespace ZF
variable (h : ZF z w)
include h

theorem assignOn (nx : named X) (P : V → V → Prop) (d : D₂ P) (B : V → Prop)
    (u : ∀ i, X i → ∃! y, P i y)
    (valid : ∀ i y, X i → P i y → B y) :
    ∃ g, fn g X B ∧ ∀ i y, G g i y ↔ X i ∧ P i y := by
  obtain ⟨a,ha⟩ := nx
  obtain ⟨g,fg,pg⟩ := h.assign a P d B (fun i hi => u i ((ha _).mp hi))
    (fun i y hi => valid i y ((ha _).mp hi))
  exact ⟨g,fg.dom (fun i => (ha i).symm),fun i y => (pg i y).trans
    (and_congr_left fun _ => ha i)⟩

theorem namedBox (a b : V) : named (box a b) := h.product a b

theorem namedTag (nx : named X) (ny : named Y) : named (joinTag z w X Y) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ha⟩ := nx
  obtain ⟨b,hb⟩ := ny
  obtain ⟨c,hc⟩ := h.union a b
  obtain ⟨d,hd⟩ := h.pair z w
  obtain ⟨s,hs⟩ := h.productBound d c
  obtain ⟨v,hv⟩ := h.sep s (joinTag z w (members a) (members b)) (by fm)
  refine ⟨v,fun x => (hv _).trans ?_⟩
  constructor
  · rintro ⟨_,t,⟨o,ta⟩|⟨o,tb⟩⟩
    · exact ⟨t,.inl ⟨o,(ha _).mp ta⟩⟩
    · exact ⟨t,.inr ⟨o,(hb _).mp tb⟩⟩
  · rintro ⟨t,⟨o,tx⟩|⟨o,ty⟩⟩
    · have ta := (ha _).mpr tx
      exact ⟨hs z t x ((hd _).mpr (.inl rfl)) ((hc _).mpr (.inl ta)) o,t,.inl ⟨o,ta⟩⟩
    · have tb := (hb _).mpr ty
      exact ⟨hs w t x ((hd _).mpr (.inr rfl)) ((hc _).mpr (.inr tb)) o,t,.inr ⟨o,tb⟩⟩

theorem idGraph (nx : named X) (xy : ∀ a, X a → Y a) :
    ∃ f, inj f X Y ∧ ∀ a b, G f a b ↔ X a ∧ a = b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,ff,pf⟩ := h.assignOn nx (fun a b => a = b) (by fm) Y
    (fun i _ => ⟨i,rfl,fun _ r => r.symm⟩) (fun a _ xa eq => eq ▸ xy _ xa)
  exact ⟨f,⟨ff,fun a b c ac bc => ((pf _ _).mp ac).2.trans
    ((pf _ _).mp bc).2.symm⟩,pf⟩

theorem equipRefl (nx : named X) : equip X X := by
  obtain ⟨f,ff,pf⟩ := h.idGraph nx (Y := X) fun _ x => x
  exact ⟨f,ff,fun a xa => ⟨a,(pf _ _).mpr ⟨xa,rfl⟩⟩⟩

theorem bijInverse (ny : named Y) (bf : bij f X Y) :
    ∃ g, bij g Y X ∧ ∀ i j, G g i j ↔ G f j i := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,fg,pg⟩ := h.assignOn ny (fun i j => G f j i) (by fm) X (by
    intro i yi
    obtain ⟨a,ai⟩ := bf.2 _ yi
    exact ⟨a,ai,fun j ji => bf.1.2 _ _ _ ji ai⟩) (fun _ _ _ ji => (bf.1.1.typed ji).1)
  have eq (i j : V) := (pg i j).trans (and_iff_right_of_imp fun ji => (bf.1.1.typed ji).2)
  refine ⟨g,⟨⟨fg,?_⟩,?_⟩,eq⟩
  · intro i j a ia ja
    have ai := (eq _ _).mp ia
    exact bf.1.1.unique ai ((eq _ _).mp ja) (bf.1.1.typed ai).1
  · intro a xa
    obtain ⟨i,ai⟩ := bf.1.1.val xa
    exact ⟨i,(eq _ _).mpr ai⟩

theorem composeInj (nx : named X) (hf : inj f X Y) (hg : inj g Y Z) :
    ∃ t, inj t X Z ∧ ∀ a c, G t a c ↔ ∃ b, G f a b ∧ G g b c := by
  have : Nonempty V := ⟨z⟩
  let P := fun a c => ∃ b, G f a b ∧ G g b c
  obtain ⟨t,ft,pt⟩ := h.assignOn nx P (by fm) Z (by
    intro a xa
    obtain ⟨b,ab⟩ := hf.1.val xa
    obtain ⟨c,bc⟩ := hg.1.val (hf.1.typed ab).2
    refine ⟨c,⟨b,ab,bc⟩,?_⟩
    rintro d ⟨b',ab',bd⟩
    rw [hf.1.unique ab' ab xa] at bd
    exact hg.1.unique bd bc (hf.1.typed ab).2)
    (fun _ _ _ ⟨_,_,bc⟩ => (hg.1.typed bc).2)
  have eq (a c : V) : G t a c ↔ P a c := (pt a c).trans
    (and_iff_right_of_imp fun ⟨_,ab,_⟩ => (hf.1.typed ab).1)
  refine ⟨t,⟨ft,?_⟩,eq⟩
  intro a b c ac bc
  obtain ⟨i,ai,ic⟩ := (eq _ _).mp ac
  obtain ⟨j,bj,jc⟩ := (eq _ _).mp bc
  exact hf.2 _ _ _ ai (hg.2 _ _ _ jc ic ▸ bj)

theorem equipTrans (nx : named X) (ef : equip X Y) (eg : equip Y Z) : equip X Z := by
  obtain ⟨f,ff,sf⟩ := ef
  obtain ⟨g,fg,sg⟩ := eg
  obtain ⟨t,ft,pt⟩ := h.composeInj nx ff fg
  refine ⟨t,ft,?_⟩
  intro c zc
  obtain ⟨b,bc⟩ := sg _ zc
  obtain ⟨a,ab⟩ := sf _ (fg.1.typed bc).1
  exact ⟨a,(pt _ _).mpr ⟨b,ab,bc⟩⟩

theorem equipSymm (ny : named Y) (ef : equip X Y) : equip Y X := by
  obtain ⟨_,bf⟩ := ef
  obtain ⟨g,bg,_⟩ := h.bijInverse ny bf
  exact ⟨g,bg⟩

theorem strictLeft (nx : named X) (ef : equip X Y) (lt : ltSize Y Z) : ltSize X Z := by
  obtain ⟨_,bf⟩ := ef
  obtain ⟨_,hg,c,zc,miss⟩ := lt
  obtain ⟨t,ft,pt⟩ := h.composeInj nx bf.1 hg
  exact ⟨t,ft,c,zc,fun ⟨_,ac⟩ => by
    obtain ⟨b,_,bc⟩ := (pt _ _).mp ac
    exact miss ⟨b,bc⟩⟩

theorem strictRight (nx : named X) (lt : ltSize X Y) (eg : equip Y Z) : ltSize X Z := by
  obtain ⟨_,hf,b,yb,miss⟩ := lt
  obtain ⟨_,bg⟩ := eg
  obtain ⟨t,ft,pt⟩ := h.composeInj nx hf bg.1
  obtain ⟨c,bc⟩ := bg.1.1.val yb
  refine ⟨t,ft,c,(bg.1.1.typed bc).2,?_⟩
  rintro ⟨a,ac⟩
  obtain ⟨v,av,vc⟩ := (pt _ _).mp ac
  exact miss ⟨a,bg.1.2 _ _ _ vc bc ▸ av⟩

theorem natSize (ni : N w i) : size w (members i) i :=
  ⟨ni,h.equipRefl (.ofSet _)⟩

end ZF
end IU842
