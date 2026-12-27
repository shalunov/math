import IU611RootCoverage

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

def RootChosen (M : Sets.{u}) [ZF M] (p q u v w h y d i : M.obj) :=
  (RootLabel M p q u v w h y d i ∧ ∀ j, M.mem j i → ¬ RootLabel M p q u v w h y d j) ∨
  ((¬ ∃ j, RootLabel M p q u v w h y d j) ∧ i = M.empty)

theorem rootChosenD {p q u v w h y d i : α → M.obj} (hp : E.V p) (hq : E.V q) (hu : E.V u) (hv : E.V v) (hw : E.V w) (hh : E.V h)
    (hy : E.V y) (hd : E.V d) (hi : E.V i) :
    L.D E (fun w' => RootChosen M (p w') (q w') (u w') (v w') (w w') (h w') (y w') (d w') (i w')) := by
  unfold RootChosen;repeat' first | apply rootLabelD | foStep

theorem rootChosenUnique (a : RootChosen M p q u v w h y d i) (b : RootChosen M p q u v w h y d j) : i = j := by
  rcases a with ⟨v,l⟩|⟨n,rfl⟩ <;> rcases b with ⟨w,t⟩|⟨m,rfl⟩
  · exact leastUnique v.1 w.1 v w l t
  · exact False.elim (m ⟨_,v⟩)
  · exact False.elim (n ⟨_,w⟩)
  rfl

theorem rootChosenExists (p q u v w h y d : M.obj) : ∃ i, RootChosen M p q u v w h y d i := by
  by_cases hs : ∃ i, RootLabel M p q u v w h y d i
  · obtain ⟨i,l⟩ := hs
    obtain ⟨_,_,m,k⟩ := leastOrd (P:=RootLabel M p q u v w h y d)
      (by apply rootLabelD <;> repeat' foStep) ⟨_,l.1,l⟩
    exact ⟨_,.inl ⟨m,k⟩⟩
  exact ⟨_,.inr ⟨hs,rfl⟩⟩

def RootRanking (M : Sets.{u}) [ZF M] (p q u v w h d y f : M.obj) :=
  GraphOn M f d ∧ ∀ a i, M.atPair f a i → RootChosen M p q u v w h y a i

theorem rootRankingExists (p q u v w h d y : M.obj) : ∃ f, RootRanking M p q u v w h d y f := by
  have ex (a) (_ : M.mem a d) : ∃ i, RootChosen M p q u v w h y a i ∧ ∀ j, RootChosen M p q u v w h y a j → j = i := by
    obtain ⟨i,v⟩ := rootChosenExists p q u v w h y a
    exact ⟨_,v,fun _ w => rootChosenUnique w v⟩
  obtain ⟨_,g,v⟩ := buildGraph (R:=RootChosen M p q u v w h y) d (by apply rootChosenD <;> repeat' foStep) ex
  refine ⟨_,g,?_⟩
  intro a i e
  obtain ⟨m,rfl⟩ := val g e
  exact v _ m

theorem RootRanking.unique (a : RootRanking M p q u v w h d y f) (b : RootRanking M p q u v w h d y g) : f = g :=
  graphExt a.1 b.1 fun _ m => rootChosenUnique (a.2 _ _ (a.1.2 _ m)) (b.2 _ _ (b.1.2 _ m))

theorem RootRanking.rep (a : RootRanking M p q u v w h d y f) : Rep M d f := by
  refine ⟨a.1,?_⟩
  intro i hi
  rcases a.2 _ _ (a.1.2 _ hi) with ⟨t,_⟩|⟨_,e⟩
  · exact t.1
  rw [e]
  exact emptyOrdinal M

theorem rootRankRange (p q u v w h d : M.obj) (small : RealImage M c a) :
    ∃ b, Family M d b ∧ RealImage M c b ∧
      ∀ f, M.mem f b ↔ ∃ y, M.mem y a ∧ RootRanking M p q u v w h d y f := by
  have df : DefRel M (RootRanking M p q u v w h d) := by
    apply L.D.binary;unfold RootRanking;repeat' first | apply rootChosenD | foStep
  have ex (y) (_ : M.mem y a) :
      ∃ f, RootRanking M p q u v w h d y f ∧ ∀ g, RootRanking M p q u v w h d y g → g = f := by
    obtain ⟨_,v⟩ := rootRankingExists p q u v w h d y
    exact ⟨_,v,fun _ k => k.unique v⟩
  obtain ⟨b,wb⟩ := replace a (R:=RootRanking M p q u v w h d)
    (by unfold RootRanking;repeat' first | apply rootChosenD | foStep) ex
  refine ⟨_,?_,partialRange df small (fun _ m => (wb _).mp m)
    (fun _ _ _ _ _ _ t v => t.unique v),wb⟩
  intro f hf
  obtain ⟨_,_,l⟩ := (wb _).mp hf
  exact l.rep

def RootAhead (M : Sets.{u}) [ZF M] (p q u v w h x y a : M.obj) :=
  ∃ i j, RootChosen M p q u v w h x a i ∧ RootChosen M p q u v w h y a j ∧ M.mem i j

theorem rootAheadIff (hd : Degrees M d) (a : RootRanking M p q u v w h d x f) (b : RootRanking M p q u v w h d y g) :
    Large M (RootAhead M p q u v w h x y) ↔ Below M f g := by
  constructor
  · intro l
    apply l.mp
    rintro o ⟨i,j,c,e,q⟩
    have v := a.1.2 _ (hd.mem o)
    have w := b.1.2 _ (hd.mem o)
    rw [rootChosenUnique c (a.2 _ _ v),rootChosenUnique e (b.2 _ _ w)] at q
    exact ⟨_,_,v,w,q⟩
  intro l
  apply (show Large M (PriorAt M f g) from l).mp
  rintro o ⟨_,_,i,j,k⟩
  exact ⟨_,_,a.2 _ _ i,b.2 _ _ j,k⟩

theorem rootRankEqual (map : GraphOn M p c)
    (a : RootRanking M p q u v w h d x f) (b : RootRanking M p q u v w h d y g)
    (ax : Large M (fun i => ∃ j, RootLabel M p q u v w h x i j))
    (ay : Large M (fun i => ∃ j, RootLabel M p q u v w h y i j))
    (eq : Martin.Same M f g) : x = y := by
  obtain ⟨_,⟨_,l,m⟩,e,t⟩ := ((show Large M (Coincide M f g) from eq).meet (ax.meet ay)).point
  exact rootLabelUnique map ((a.2 _ _ l).resolve_right (fun h => h.1 e)).1
    ((b.2 _ _ m).resolve_right (fun h => h.1 t)).1

end IU611.Fusion
