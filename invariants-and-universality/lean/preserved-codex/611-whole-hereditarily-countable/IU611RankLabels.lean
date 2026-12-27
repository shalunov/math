import IU611LocalLabels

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

def Ranking (M : Sets.{u}) [ZF M] (p u d y f : M.obj) :=
  GraphOn M f d ∧ ∀ a i, M.atPair f a i → Chosen M p u y a i

theorem rankingExists (p u d y : M.obj) : ∃ f, Ranking M p u d y f := by
  have ex (a) (_ : M.mem a d) : ∃ i, Chosen M p u y a i ∧ ∀ j, Chosen M p u y a j → j = i := by
    obtain ⟨i,v⟩ := chosenExists p u y a
    exact ⟨_,v,fun _ w => chosenUnique w v⟩
  obtain ⟨_,g,v⟩ := buildGraph (R:=Chosen M p u y) d (by apply chosenD <;> repeat' foStep) ex
  refine ⟨_,g,?_⟩
  intro a i e
  obtain ⟨m,rfl⟩ := val g e
  exact v _ m

theorem Ranking.unique (a : Ranking M p u d y f) (b : Ranking M p u d y g) : f = g :=
  graphExt a.1 b.1 fun _ m => chosenUnique (a.2 _ _ (a.1.2 _ m)) (b.2 _ _ (b.1.2 _ m))

theorem Ranking.rep (a : Ranking M p u d y f) : Rep M d f := by
  refine ⟨a.1,?_⟩
  intro i hi
  rcases a.2 _ _ (a.1.2 _ hi) with ⟨t,_⟩|⟨_,e⟩
  · exact t.1
  rw [e]
  exact emptyOrdinal M

theorem rankRange (p u d : M.obj) (small : RealImage M c a) :
    ∃ b, Family M d b ∧ RealImage M c b ∧
      ∀ f, M.mem f b ↔ ∃ y, M.mem y a ∧ Ranking M p u d y f := by
  have df : DefRel M (Ranking M p u d) := by
    apply L.D.binary;unfold Ranking;repeat' first | apply chosenD | foStep
  have ex (y) (_ : M.mem y a) :
      ∃ f, Ranking M p u d y f ∧ ∀ g, Ranking M p u d y g → g = f := by
    obtain ⟨_,v⟩ := rankingExists p u d y
    exact ⟨_,v,fun _ k => k.unique v⟩
  obtain ⟨b,w⟩ := replace a (R:=Ranking M p u d)
    (by unfold Ranking;repeat' first | apply chosenD | foStep) ex
  refine ⟨_,?_,partialRange df small (fun _ m => (w _).mp m)
    (fun _ _ _ _ _ _ t v => t.unique v),w⟩
  intro f hf
  obtain ⟨_,_,l⟩ := (w _).mp hf
  exact l.rep

def Ahead (M : Sets.{u}) [ZF M] (p u x y a : M.obj) :=
  ∃ i j, Chosen M p u x a i ∧ Chosen M p u y a j ∧ M.mem i j

theorem aheadIff (hd : Degrees M d) (a : Ranking M p u d x f) (b : Ranking M p u d y g) :
    Large M (Ahead M p u x y) ↔ Below M f g := by
  constructor
  · intro l
    apply l.mp
    rintro o ⟨i,j,c,e,q⟩
    have v := a.1.2 _ (hd.mem o)
    have w := b.1.2 _ (hd.mem o)
    rw [chosenUnique c (a.2 _ _ v),chosenUnique e (b.2 _ _ w)] at q
    exact ⟨_,_,v,w,q⟩
  intro l
  apply (show Large M (PriorAt M f g) from l).mp
  rintro o ⟨_,_,i,j,k⟩
  exact ⟨_,_,a.2 _ _ i,b.2 _ _ j,k⟩

theorem rankEqual (map : GraphOn M p c)
    (a : Ranking M p u d x f) (b : Ranking M p u d y g)
    (ax : Large M (fun i => ∃ j, Label M p u x i j))
    (ay : Large M (fun i => ∃ j, Label M p u y i j))
    (eq : Martin.Same M f g) : x = y := by
  obtain ⟨_,⟨_,l,m⟩,e,t⟩ := ((show Large M (Coincide M f g) from eq).meet (ax.meet ay)).point
  exact labelUnique map ((a.2 _ _ l).resolve_right (fun h => h.1 e)).1
    ((b.2 _ _ m).resolve_right (fun h => h.1 t)).1

end IU611.Fusion
