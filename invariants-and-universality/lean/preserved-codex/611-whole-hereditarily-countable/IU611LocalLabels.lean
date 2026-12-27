import IU611LocalCells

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

/- A label need not be an element of the smaller universe. All of its
   representatives in one local cell are evaluated by the original map. -/
def Label (M : Sets.{u}) [ZF M] (p u y d i : M.obj) :=
  M.Ordinal i ∧ ∃ t b x, Seed M u d t ∧ LocalAt M t u i b ∧ M.mem x b ∧
    ∀ z, M.mem z b → M.atPair p z y

theorem labelD {p u y d i : α → M.obj} (hp : E.V p) (hu : E.V u)
    (hy : E.V y) (hd : E.V d) (hi : E.V i) :
    L.D E (fun w => Label M (p w) (u w) (y w) (d w) (i w)) := by
  unfold Label;repeat' first | apply seedD | apply localD | foStep

theorem labelUnique (g : GraphOn M p c) (a : Label M p u x d i)
    (b : Label M p u y d i) : x = y := by
  obtain ⟨o,_,_,_,s,h,m,k⟩ := a
  obtain ⟨_,_,_,_,v,w,_,l⟩ := b
  obtain rfl := tcUnique s v
  obtain rfl := localUnique s.2.1 s.param o h w
  exact (val g (k _ m)).2.trans (val g (l _ m)).2.symm

theorem labelAvailable (ad : ADPlus M) (hc : Cantor M c)
    (code : ReadsGraph M c r u d b l f n)
    (sm : M.AtMost t M.omega) (m : M.Map p c t) (k : Kernel M c p r)
    (hx : M.mem x c) : Large M (fun v => ∃ i, Label M p u (M.app p x) v i) := by
  apply (Martin.present hc hx u).mp
  intro o w
  obtain ⟨a,ha⟩ := tcExists (M.pair u (IU823FO.degree o))
  have s : Seed M u (IU823FO.degree o) a := ha
  let N := model ha.2.1
  let J := inc ha.2.1
  haveI : ZF N := modelZF _
  let X : N.obj := ⟨x,w a ha⟩
  obtain ⟨C,R,g⟩ := localGraph hc code ha.2.1 s.param
  have mx : N.mem X C := (g.2.2.1 X).mpr hx
  obtain ⟨B,ob,sub,xb,v⟩ := localCells ad hc code sm m k s g mx
  obtain ⟨i,hi,h⟩ := ordinalDecoding.mp ob
  have oi := (innerOrdinalIff ha.2.1 i).mpr hi
  refine ⟨_,oi,a,J.up B,_,ha,(localAtIff ha.2.1 ⟨u,s.param⟩ i B).mpr h,J.mem.mpr xb,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (J.members _ _).mp hz
  have my := (g.2.2.1 y).mp (sub _ hy)
  have eq := (k.2 _ _ hx my).mp ((g.2.2.2 _ _ mx (sub _ hy)).mp (v _ hy))
  rw [eq]
  exact (m.2 _ my).2

def Chosen (M : Sets.{u}) [ZF M] (p u y d i : M.obj) :=
  (Label M p u y d i ∧ ∀ j, M.mem j i → ¬ Label M p u y d j) ∨
  ((¬ ∃ j, Label M p u y d j) ∧ i = M.empty)

theorem chosenD {p u y d i : α → M.obj} (hp : E.V p) (hu : E.V u)
    (hy : E.V y) (hd : E.V d) (hi : E.V i) :
    L.D E (fun w => Chosen M (p w) (u w) (y w) (d w) (i w)) := by
  unfold Chosen;repeat' first | apply labelD | foStep

theorem chosenUnique (a : Chosen M p u y d i) (b : Chosen M p u y d j) : i = j := by
  rcases a with ⟨v,l⟩|⟨n,rfl⟩ <;> rcases b with ⟨w,t⟩|⟨m,rfl⟩
  · exact leastUnique v.1 w.1 v w l t
  · exact False.elim (m ⟨_,v⟩)
  · exact False.elim (n ⟨_,w⟩)
  rfl

theorem chosenExists (p u y d : M.obj) : ∃ i, Chosen M p u y d i := by
  by_cases h : ∃ i, Label M p u y d i
  · obtain ⟨i,h⟩ := h
    obtain ⟨_,_,m,k⟩ := leastOrd (P:=Label M p u y d)
      (by apply labelD <;> repeat' foStep) ⟨_,h.1,h⟩
    exact ⟨_,.inl ⟨m,k⟩⟩
  exact ⟨_,.inr ⟨h,rfl⟩⟩

end IU611.Fusion
