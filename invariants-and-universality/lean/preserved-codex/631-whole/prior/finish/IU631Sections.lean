import IU631Fixed
import IU633Quot
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


open IU633FO
variable {I : Iso M Z} {s t : M.obj}
namespace Chart
def prod (D : Chart I A s) (E : Chart I B t) :
    Chart I (A.prod B) (IU633FO.cart M s t) where
  c x := M.ordered (D.c x.1) (E.c x.2)
  injective := by
    intro a b e
    obtain ⟨r,l⟩ := IU823FO.op_inj (M:=M) e
    exact Prod.ext (D.injective r) (E.injective l)
  exact x := by
    rw [IU633FO.cart_spec (M:=M)]
    constructor
    · rintro ⟨a,b,rfl,ha,hb⟩
      obtain ⟨v,rfl⟩ := (D.exact _).mp ha
      obtain ⟨w,rfl⟩ := (E.exact _).mp hb
      exact ⟨(v,w),rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨_,_,rfl,D.inside _,E.inside _⟩
  val := ((D.val.up B).pairing (E.val.comp (r:=Prod.snd) (V.snd A B))).congr
    fun _ => (I.ordered _ _).symm


theorem decode33 (D : Chart I A s) {R : M.obj} (hR : (model M).full s R) :
    Full A {a | M.mem (D.c a) R} := by
  obtain ⟨sub,g,⟨⟨_,single,ex⟩,inj⟩,onto⟩ := hR
  apply D.decode (g:=g) sub
  · intro x hx
    obtain ⟨y,hy,hx'⟩ := ex _ hx
    exact ⟨y,⟨hy,hx'⟩,fun _ h => single h.2 hx'⟩
  · intro y hy
    obtain ⟨x,hx,hx'⟩ := onto _ hy
    exact ⟨x,⟨hx,hx'⟩,fun _ h => inj _ _ _ h.2 hx'⟩

theorem encode33 [Small.{0} α] (D : Chart I A s) {S : Set α} (hs : Full A S) :
    ∃ R, (model M).full s R ∧ ∀ a, M.mem (D.c a) R ↔ a ∈ S := by
  obtain ⟨R,g,r,u,v,w⟩ := D.range hs
  have e {a b} (h : M.mem (M.ordered a b) g) : M.mem a s ∧ M.mem b R := by
    obtain ⟨x,y,hx,hy,eq⟩ := u _ h
    obtain ⟨rfl,rfl⟩ := IU823FO.op_inj (M:=M) eq
    exact ⟨hx,hy⟩
  refine ⟨R,⟨?_,g,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := (r _).mp ha
    exact D.inside x
  · intro p hp
    obtain ⟨x,y,hx,hy,eq⟩ := u _ hp
    exact (cart_spec (M:=M) _ _ _).mpr ⟨x,y,eq,hx,hy⟩
  · intro x y z h k
    exact (v _ (e h).1).unique ⟨(e h).2,h⟩ ⟨(e k).2,k⟩
  · exact fun x hx => (v x hx).exists
  · intro x y z h k
    exact (w _ (e h).2).unique ⟨(e h).1,h⟩ ⟨(e k).1,k⟩
  · exact fun y hy => (w y hy).exists
  · intro a
    rw [r]
    exact ⟨fun ⟨_,hx,p⟩ => (D.injective p).symm ▸ hx,fun h => ⟨a,h,rfl⟩⟩
end Chart

variable (I : Iso M Z)

def rep (a : QuotM L) := I.embedReal ((q_onto L a).choose)
theorem represents (a : QuotM L) :
    qc I a = InternalJ.cls (rep I a) := by
  apply I.inj
  rw [qo,classOut,rep,I.project_embed]
  exact congrArg (Q Z).c (q_onto L a).choose_spec.symm

theorem classCross (a : QuotM L) (r : IU823FO.Real M) :
    qc I a = InternalJ.cls r ↔ IU633FO.cls (rep I a) = IU633FO.cls r := by
  rw [represents,InternalJ.cls_eq,IU633FO.cls_eq]
  rfl

def graphChart (hq : QuotSet M s) : Chart I (Q Z) s where
  c a := IU633FO.cls (rep I a)
  injective := by
    intro a b e
    exact qj I (((classCross I a _).mpr e).trans (represents I b).symm)
  exact x := by
    rw [hq]
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨a,p⟩ := ((QChart I).exact _).mp ((InternalJ.mem_quot M _).mpr ⟨r,rfl⟩)
      exact ⟨a,((classCross I a _).mp p.symm).symm⟩
    · rintro ⟨a,rfl⟩; exact ⟨_,rfl⟩
  val := by
    obtain ⟨g,hg⟩ := rangeR (M:=M)
      (f:=fun x => M.ordered (InternalJ.cls x) (IU633FO.cls x))
      ((InternalJ.v_cls (IU823FO.RV.view (IU823FO.V.root _))).ord
        (clsDef (IU823FO.RV.view (IU823FO.V.root _))))
    refine ⟨I.out g,I.inside _,?_⟩
    intro a v
    rw [← qo I]
    constructor
    · intro h
      obtain ⟨p,eq,hp⟩ := I.onto h
      obtain ⟨r,rfl⟩ := (hg _).mp hp
      rw [I.ordered] at eq
      obtain ⟨e,u⟩ := ZFSet.pair_injective eq
      rw [← u]
      exact congrArg _ ((classCross I a r).mp (I.inj e.symm)).symm
    · rintro rfl
      rw [← I.ordered,← I.elem,hg]
      exact ⟨rep I a,by rw [represents]⟩

end IU631Final
