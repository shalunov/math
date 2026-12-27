import IU611RootRanks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Earlier (M : Sets.{u}) [ZF M] (p q u v w h x y : M.obj) :=
  Large M (RootAhead M p q u v w h x y)

theorem earlierD {p q u v w h x y : α → M.obj} (hp : E.V p) (hq : E.V q)
    (hu : E.V u) (hv : E.V v) (hw : E.V w) (hh : E.V h) (hx : E.V x) (hy : E.V y) :
    L.D E (fun a => Earlier M (p a) (q a) (u a) (v a) (w a) (h a) (x a) (y a)) := by
  simp only [Earlier,largeIff,BaseAt,RootAhead,Baire]
  repeat' first | apply rootChosenD | coneStep

theorem rootMinimum (ad : ADPlus M) (hc : Cantor M c)
    (p q u v w h : M.obj) (small : RealImage M c a) (ne : a ≠ M.empty) :
    ∃ x, M.mem x a ∧ ∀ y, M.mem y a → ¬ Earlier M p q u v w h y x := by
  obtain ⟨d,hd⟩ := degreesExist M
  obtain ⟨b,fam,sm,g⟩ := rootRankRange p q u v w h d small
  obtain ⟨y,my,_⟩ := z.foundation _ ne
  obtain ⟨_,hg⟩ := rootRankingExists p q u v w h d y
  have mb := (g _).mpr ⟨_,my,hg⟩
  obtain ⟨f,mf,l⟩ := minimumOfRealImage ad.ad ad.dc hc hd fam sm (fun e => z.empty_spec _ (e ▸ mb))
  obtain ⟨x,hx,k⟩ := (g _).mp mf
  refine ⟨x,hx,?_⟩
  intro y hy e
  obtain ⟨_,j⟩ := rootRankingExists p q u v w h d y
  exact l _ ((g _).mpr ⟨_,hy,j⟩) ((rootAheadIff hd j k).mp e)

def RootOrder (M : Sets.{u}) [ZF M] (p q u v w h r : M.obj) :=
  ∃ t, TC M h t ∧ Square M r t ∧ ∀ x y, M.mem x t → M.mem y t →
    (M.atPair r x y ↔ Earlier M p q u v w h x y)

theorem rootOrderD (p q u v w : M.obj) : DefRel M (RootOrder M p q u v w) := by
  apply L.D.binary;unfold RootOrder Square;repeat' first | apply earlierD | foStep

theorem rootOrderUnique (j : RootOrder M p q u v w h r)
    (k : RootOrder M p q u v w h s) : r = s := by
  obtain ⟨_,b,sq,l⟩ := j
  obtain ⟨_,d,sp,e⟩ := k
  obtain rfl := tcUnique b d
  apply z.ext
  intro x
  constructor
  · intro m
    obtain ⟨_,_,a,b,rfl⟩ := sq _ m
    exact (e _ _ a b).mpr ((l _ _ a b).mp m)
  intro m
  obtain ⟨_,_,a,b,rfl⟩ := sp _ m
  exact (l _ _ a b).mpr ((e _ _ a b).mp m)

end IU611.Fusion
