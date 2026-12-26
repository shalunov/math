import IU4102HeightOneInterval
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Full exact raw carrier and transported prefix/interval geometry at
the literal first height. All binary-real rosters are represented,
including repetitions; the point-label is its actual range set. -/
theorem actualHeightOneGeometry (H : ZF V) {w a L C E Q z : V}
    (hw : omega w) (ha : ord a) (hz : void z) (one : succ z a)
    (lad : ladder w a L) (t : tower w a L C E Q) :
    ∃ B X F D p R P,
      (∀ r, r ∈ B ↔ row C z r) ∧ (∀ x, x ∈ X ↔ OneDiagram w B x) ∧
      (∀ d, d ∈ D ↔ row Q a d) ∧
      RankLabels X a F ∧ LabelQuotient X D a F p ∧
      fam R (el a) ∧
      (∀ j x A, j ∈ a → (rel F j x A ↔ x ∈ X ∧ RangeSet x A)) ∧
      (∀ j, le j a → ∀ x y u v, val p x u → val p y v → (meet R j x y ↔ meet P j u v)) ∧
      PrefixGeometry Q a P ∧ Attained Q P a := by
  obtain ⟨B,X,p,q,b,bB,hX,gp,sp,gq,_,gb,ib,_,eq,com⟩ :=
    oneDiagramPresentation H t lad ha hz one
  obtain ⟨D,hD⟩ := rowSet t.2.2.1 (show le a a from .inr rfl)
  have typ : row Q a = el D := funext fun d => propext (hD d).symm
  have gp' : graph p (el X) (el D) := typ ▸ gp
  have sp' : onto p (el D) := typ ▸ sp
  have za := (one z).mpr (.inr rfl)
  have elt (i : V) (hi : i ∈ a) : i = z := ((one i).mp hi).elim (fun e => (hz i e).elim) id
  obtain ⟨F,fF,eF⟩ := constantGraph (A := el a) (B := fun _ => True) H
    ⟨a,fun _ => Iff.rfl⟩ (c := q) trivial
  have vF (j : V) (ja : j ∈ a) (x A : V) : rel F j x A ↔ val q x A := by
    constructor
    · rintro ⟨f,jf,xa⟩
      exact ((eF j f).mp jf).2 ▸ xa
    · exact fun xa => ⟨q,(eF j q).mpr ⟨ja,rfl⟩,xa⟩
  have L : RankLabels X a F := ⟨fF,fun j f jf =>
    ((eF j f).mp jf).2.symm ▸ retype gq (fun _ _ _ => trivial)⟩
  have label (j x A : V) (ja : j ∈ a) : rel F j x A ↔ x ∈ X ∧ RangeSet x A :=
    (vF j ja x A).trans (eq x A)
  have K (x y : V) (hx : x ∈ X) (hy : y ∈ X) :
      kernel p x y ↔ kernel q x y := by
    obtain ⟨u,xu⟩ := total gp hx
    obtain ⟨v,yv⟩ := total gp hy
    obtain ⟨A,xA⟩ := total gq hx
    obtain ⟨B',yB⟩ := total gq hy
    have ub := com x u A xu xA
    have vb := com y v B' yv yB
    refine (kerEq gp xu yv).trans (?_ : u = v ↔ A = B') |>.trans (kerEq gq xA yB).symm
    constructor
    · intro e
      subst v
      exact unique gb ub vb
    · intro e
      subst B'
      exact ib u v A ub vb
  have Qp : LabelQuotient X D a F p := ⟨gp',sp',fun x y hx hy =>
    (K x y hx hy).trans ⟨fun ⟨A,xA,yA⟩ j h => ⟨A,(vF j h x A).mpr xA,(vF j h y A).mpr yA⟩,
      fun h => by
        obtain ⟨A,xA,yA⟩ := h z za
        exact ⟨A,(vF z za x A).mp xA,(vF z za y A).mp yA⟩⟩⟩
  obtain ⟨R,P,rR,rP,_,eP,agree,top⟩ := prefixReadout H ha L Qp
  have pEq (j x y : V) (hj : j ∈ a) :
      rel P j x y ↔ x ∈ D ∧ y ∈ D ∧ x = y := by
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨dx,dy,_⟩ := (eP j x y hj).mp h
      refine ⟨dx,dy,(top x y dx dy).mp ?_⟩
      intro k hk
      exact ((elt j hj).trans (elt k hk).symm) ▸ h
    · rintro ⟨dx,_,rfl⟩
      obtain ⟨u,ux⟩ := sp' x dx
      exact (eP j x x hj).mpr
        ⟨dx,dx,u,u,ux,ux,labelRefl L hj (typed gp' ux).1⟩
  have base : PrefixBase Q a P := by
    refine ⟨rP,?_,?_,?_,?_⟩
    · intro i hi x hx
      exact (pEq i x x hi).mpr ⟨(hD x).mpr hx,(hD x).mpr hx,rfl⟩
    · intro i hi x y h
      obtain ⟨dx,dy,e⟩ := (pEq i x y hi).mp h
      exact (pEq i y x hi).mpr ⟨dy,dx,e.symm⟩
    · intro i hi x y z' h r
      obtain ⟨dx,_,e⟩ := (pEq i x y hi).mp h
      obtain ⟨_,dz,f⟩ := (pEq i y z' hi).mp r
      exact (pEq i x z' hi).mpr ⟨dx,dz,e.trans f⟩
    · exact fun x y cx cy h => (top x y ((hD x).mpr cx) ((hD y).mpr cy)).mp h
  exact ⟨B,X,F,D,p,R,P,bB,hX,hD,L,Qp,rR,label,agree,
    heightOneForward H ha hz one base,heightOneAttained H hw ha hz one lad t base⟩

end IU4102.Native
