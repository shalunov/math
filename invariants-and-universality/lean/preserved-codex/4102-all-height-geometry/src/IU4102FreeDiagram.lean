import IU4102FreeStage
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeItem (w a L W u f S E' d z g e t X I D₀ i r : V) : Prop :=
  ((¬ ∃ b, val f b i) ∧ val D₀ i r) ∨ ∃ b, val f b i ∧ FreeStage w a L W u f S E' d z g e t X I b i r

def freeItemF (w a L W u f S E' d z g e t X I D₀ i r : Nat) : F :=
  alt (both (.imp (ex (valF (f+1) 0 (i+1))) .bot) (valF D₀ i r))
    (ex (both (valF (f+1) 0 (i+1)) (freeStageF (w+1) (a+1) (L+1) (W+1) (u+1) (f+1) (S+1) (E'+1) (d+1) (z+1) (g+1) (e+1) (t+1) (X+1) (I+1) 0 (i+1) (r+1))))

theorem freeItemS (s : Nat → V) (w a L W u f S E' d z g e t X I D₀ i r : Nat) :
    sat (freeItemF w a L W u f S E' d z g e t X I D₀ i r) s ↔
      FreeItem (s w) (s a) (s L) (s W) (s u) (s f) (s S) (s E') (s d) (s z) (s g) (s e) (s t) (s X) (s I) (s D₀) (s i) (s r) := by
  simp only [freeItemF,FreeItem,orS,andS,Not,sat,exS,valS,freeStageS,push]

def FreeDiagram (w a L W u f S E' d z g e t X I D₀ D : V) : Prop :=
  fam D (el a) ∧ ∀ i r, val D i r ↔ i ∈ a ∧ FreeItem w a L W u f S E' d z g e t X I D₀ i r

def freeDiagramF (w a L W u f S E' d z g e t X I D₀ D : Nat) : F :=
  both (rankFamF a D) <| .all <| .all <| iffF (valF (D+2) 1 0) <| both (.mem 1 (a+2))
    (freeItemF (w+2) (a+2) (L+2) (W+2) (u+2) (f+2) (S+2) (E'+2) (d+2) (z+2) (g+2) (e+2) (t+2) (X+2) (I+2) (D₀+2) 1 0)

theorem freeDiagramS (s : Nat → V) (w a L W u f S E' d z g e t X I D₀ D : Nat) :
    sat (freeDiagramF w a L W u f S E' d z g e t X I D₀ D) s ↔
      FreeDiagram (s w) (s a) (s L) (s W) (s u) (s f) (s S) (s E') (s d) (s z) (s g) (s e) (s t) (s X) (s I) (s D₀) (s D) := by
  simp only [freeDiagramF,FreeDiagram,andS,rankFamS,sat,iffS,valS,freeItemS,push]

theorem FixedBank.makeFreeDiagram (H : ZF V)
    {w a L W C E P A G K M X₀ B u v d f S C' E' Q' z g e X I D₀ : V}
    (h : FixedBank w a L C E W P A G K M X₀ B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (free : FreeLadder w a L u v d f S) (tw' : tower w d S C' E' Q')
    (zw : z ∈ w) (zz : void z) (tag : ReservedTag C' E' z g e)
    (sym : Letters w d S C' X I) (base : D₀ ∈ X₀) (t : V) :
    ∃ D, D ∈ X₀ ∧ ∀ D', FreeDiagram w a L W u f S E' d z g e t X I D₀ D' ↔ D' = D := by
  have ov := leOrd ha free.bounds.2.1
  have od := leOrd ha free.bounds.2.2
  have rd := (h.raw D₀).mp base
  have test (i : V) (ia : i ∈ a) :
      ∃ r, EntryFits w i r ∧ ∀ r', FreeItem w a L W u f S E' d z g e t X I D₀ i r' ↔ r' = r := by
    by_cases occ : ∃ b, val f b i
    · obtain ⟨b,bi⟩ := occ
      obtain ⟨r,fit,er⟩ := h.makeFreeStage H hw ha lad free tw' zw zz tag sym bi t
      refine ⟨r,fit,fun r' => ⟨?_,fun e => .inr ⟨b,bi,(er r').mpr e⟩⟩⟩
      rintro (⟨no,_⟩|⟨c,ci,st⟩)
      · exact (no ⟨b,bi⟩).elim
      · have eq := tailUnique H (free.order.index H ov od ci) (free.order.index H ov od bi)
        exact (er r').mp (eq ▸ st)
    · obtain ⟨r,ir⟩ := total rd.family ia
      refine ⟨r,⟨rd.base i r ir,fun ⟨j,sj⟩ => rd.successor i j r ir sj,rd.limit i r ir⟩,
        fun r' => ⟨?_,fun e => .inl ⟨occ,e.symm ▸ ir⟩⟩⟩
      rintro (⟨_,ir'⟩|⟨c,ci,_⟩)
      · exact unique rd.family ir' ir
      · exact (occ ⟨c,ci⟩).elim
  obtain ⟨D,gd,ed⟩ := codedGraph (A := el a) (T := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    (FreeItem w a L W u f S E' d z g e t X I D₀) (freeItemF 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 1 0)
    (push w (push a (push L (push W (push u (push f (push S (push E' (push d (push z (push g (push e (push t (push X (push I (fun _ => D₀))))))))))))))))
    (by intros; simp only [freeItemS,push]) (by
      intro i ia
      obtain ⟨r,_,er⟩ := test i ia
      exact ⟨r,trivial,er⟩)
  have fit (i r : V) (ir : val D i r) : EntryFits w i r := by
    obtain ⟨ia,it⟩ := (ed i r).mp ir
    obtain ⟨_,ok,e⟩ := test i ia
    exact ((e r).mp it).symm ▸ ok
  exact ⟨D,(h.raw D).mpr ⟨gd,fun i r ir => (fit i r ir).1,
    fun i j r ir sj => (fit i r ir).2.1 ⟨j,sj⟩,fun i r ir => (fit i r ir).2.2⟩,
    fun D' => ⟨fun p => graphValUnique H p.1 gd (fun i r => (p.2 i r).trans (ed i r).symm),
      fun eq => eq.symm ▸ (show FreeDiagram w a L W u f S E' d z g e t X I D₀ D from ⟨gd,ed⟩)⟩⟩

theorem FreeDiagram.read (H : ZF V) {w a L W u f S E' d z g e t X I D₀ D v b i r : V}
    (diag : FreeDiagram w a L W u f S E' d z g e t X I D₀ D) (ha : ord a) (free : FreeLadder w a L u v d f S)
    (bi : val f b i) (ir : val D i r) : FreeStage w a L W u f S E' d z g e t X I b i r := by
  obtain ⟨c,ci,st⟩ := ((diag.2 i r).mp ir).2.resolve_left fun e => e.1 ⟨b,bi⟩
  have ov := leOrd ha free.bounds.2.1
  have od := leOrd ha free.bounds.2.2
  exact (tailUnique H (free.order.index H ov od ci) (free.order.index H ov od bi)) ▸ st

theorem FreeDiagram.initial {w a L W u f S E' d z g e t X I D₀ D v : V}
    (diag : FreeDiagram w a L W u f S E' d z g e t X I D₀ D) (ha : ord a) (free : FreeLadder w a L u v d f S) :
    ∀ i, i ∈ u → ∀ r, val D i r ↔ val D₀ i r := by
  intro i iu r
  have ia := ha.1 u (subOfLe ha free.bounds.2.1 u free.bounds.1) i iu
  have no : ¬ ∃ b, val f b i := fun ⟨_,bi⟩ => (typed free.order.dom bi).2.2 iu
  exact (diag.2 i r).trans ⟨fun t' => (t'.2.resolve_right (fun ⟨b,bi,_⟩ => no ⟨b,bi⟩)).2,
    fun v' => ⟨ia,.inl ⟨no,v'⟩⟩⟩

end IU4102.Native
