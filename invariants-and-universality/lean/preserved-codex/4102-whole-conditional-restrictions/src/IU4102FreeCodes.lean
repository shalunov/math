import IU4102FreeCentre
import IU4102FreeWing
import IU4102ActiveTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P p₂ q₂ e₂ e₀ A B m n b : V}

/-- The first projection supplies the wing generator, centre background
and common prefix. The second projection is the original typed chart. -/
def FreeCodes (w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P : V) : Prop :=
  ∀ z, z ∈ P ↔ maps z w w ∧ ∃ a s b y l h D T Y A B,
    val u z a ∧ val v z s ∧ val u a b ∧ val v a y ∧ val u b l ∧ val v b h ∧
    val p l D ∧ val p h T ∧ val p y Y ∧ val V₀ s A ∧ val V₁ s B ∧
    RawBelow Y A k ∧ FreeWing i j c₃ r f t D A ∧ FreeCentre i c₀ p₀ q₀ T B

set_option maxHeartbeats 1400000 in
theorem freeCodes (H : ZF V) (w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ : V) :
    ∃ P, FreeCodes w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P := by
  obtain ⟨S,gs⟩ := graphSpace H w w
  obtain ⟨P,rule⟩ := sep H S (fun z => ∃ a s b y l h D T Y A B,
    val u z a ∧ val v z s ∧ val u a b ∧ val v a y ∧ val u b l ∧ val v b h ∧
    val p l D ∧ val p h T ∧ val p y Y ∧ val V₀ s A ∧ val V₁ s B ∧
    RawBelow Y A k ∧ FreeWing i j c₃ r f t D A ∧ FreeCentre i c₀ p₀ q₀ T B)
    (ex <| ex <| ex <| ex <| ex <| ex <| ex <| ex <| ex <| ex <| ex <|
      both (valF 23 11 10) <| both (valF 24 11 9) <| both (valF 23 10 8) <|
      both (valF 24 10 7) <| both (valF 23 8 6) <| both (valF 24 8 5) <|
      both (valF 22 6 4) <| both (valF 22 5 3) <| both (valF 22 7 2) <|
      both (valF 25 9 1) <| both (valF 26 9 0) <| both (rawBelowF 2 1 12) <|
      both (freeWingF 13 14 15 16 17 18 4 1) (freeCentreF 13 19 20 21 3 0))
    (push k <| push i <| push j <| push c₃ <| push r <| push f <| push t <|
      push c₀ <| push p₀ <| push q₀ <| push p <| push u <| push v <| push V₀ fun _ => V₁)
    (by intro; simp only [exS,andS,valS,rawBelowS,freeWingS,freeCentreS,push])
  exact ⟨P,fun x => (rule x).trans (and_congr (gs x) Iff.rfl)⟩

/-- Agreement of two links persists at a limit. Their member slots may
differ, and the statement includes indices outside the diagram. -/
theorem PhysicalChart.linkLimit (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i)
    (ax : A ∈ X) (bx : B ∈ X)
    (hit : ∀ d, d ∈ w → ∃ A' B', A' ∈ X ∧ B' ∈ X ∧
      Near w I z o N d A' A ∧ Near w I z o N d B' B ∧
        (LinkBit A' i m n ↔ LinkBit B' i b n)) :
    LinkBit A i m n ↔ LinkBit B i b n := by
  have settle (x : V) : ∃ l, l ∈ w ∧ ∀ d U U', sub l d → U ∈ X → U' ∈ X →
      Near w I z o N d U U' → (LinkBit U i x n ↔ LinkBit U' i x n) := by
    by_cases ok : i ∈ a ∧ x ∈ w ∧ n ∈ w
    · obtain ⟨q,pos⟩ := bank.position H hw num ok.1 ok.2.1 ok.2.2
      obtain ⟨l,lw,ql⟩ := hw.1.2 _ (pos.extent bank).1
      exact ⟨l,lw,fun _ _ _ ld ux ux' near => near.keepsLink
        ((chart.space _).mp ux) ((chart.space _).mp ux') bank ki (ld q (succMem ql)) pos⟩
    have absent {U : V} (ux : U ∈ X) : ¬ LinkBit U i x n := by
      intro bit
      have raw := (chart.space _).mp ux
      have inds := raw.linkIndices ki bit
      obtain ⟨_,⟨_,uf,_⟩,_⟩ := bit
      exact ok ⟨(typed raw.family uf).1,inds⟩
    obtain ⟨l,lw,_⟩ := hw.1.1
    exact ⟨l,lw,fun _ _ _ _ ux ux' _ => iff_of_false (absent ux) (absent ux')⟩
  obtain ⟨_,lw,left⟩ := settle m
  obtain ⟨_,rw,right⟩ := settle b
  obtain ⟨d,dw,ld,rd⟩ := jointLength H hw lw rw
  obtain ⟨A',B',ax',bx',na,nb,eq⟩ := hit d dw
  exact (left _ _ _ ld ax' ax na).symm.trans (eq.trans (right _ _ _ rd bx' bx nb))

set_option maxHeartbeats 1400000 in
theorem FreeCodes.closed (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j)
    (spec : FreeCodes w k i j c₃ r f t c₀ p₀ q₀ p u v V₀ V₁ P) :
    ClosedCodes w P := by
  refine ⟨fun x xp => ((spec x).mp xp).1,?_⟩
  intro x gx approx
  obtain ⟨a',xa⟩ := total prod.fst gx
  obtain ⟨s,xs⟩ := total prod.snd gx
  obtain ⟨b,ab⟩ := total prod.fst (typed prod.fst xa).2
  obtain ⟨y,ay⟩ := total prod.snd (typed prod.fst xa).2
  obtain ⟨l,bl⟩ := total prod.fst (typed prod.fst ab).2
  obtain ⟨h,bh⟩ := total prod.snd (typed prod.fst ab).2
  obtain ⟨D,lD⟩ := total chart.fn (typed prod.fst bl).2
  obtain ⟨T,hT⟩ := total chart.fn (typed prod.snd bh).2
  obtain ⟨Y,yY⟩ := total chart.fn (typed prod.snd ay).2
  obtain ⟨A,sA⟩ := total full.graphs.1 (typed prod.snd xs).2
  obtain ⟨B,sB⟩ := total full.graphs.2 (typed prod.snd xs).2
  have dx := (typed chart.fn lD).2
  have tx := (typed chart.fn hT).2
  have yx := (typed chart.fn yY).2
  have ax := (typed full.graphs.1 sA).2
  have bx := (typed full.graphs.2 sB).2
  have hit (d : V) (dw : d ∈ w) : ∃ D' T' Y' A' B',
      D' ∈ X ∧ T' ∈ X ∧ Y' ∈ X ∧ A' ∈ X ∧ B' ∈ X ∧
      Near w I z o N d D' D ∧ Near w I z o N d T' T ∧ Near w I z o N d Y' Y ∧
      Near w I z o N d A' A ∧ Near w I z o N d B' B ∧
      RawBelow Y' A' k ∧ FreeWing i j c₃ r f t D' A' ∧ FreeCentre i c₀ p₀ q₀ T' B' := by
    obtain ⟨x',xp,word⟩ := approx d dw
    obtain ⟨_,_,_,_,_,_,_,D',T',Y',A',B',xa',xs',ab',ay',bl',bh',lD',hT',yY',sA',sB',
      pre,wing,centre⟩ := (spec x').mp xp
    obtain ⟨aa,ss⟩ := (prod.prefixEq _ _ _ _ _ _ _ xa' xs' xa xs dw).mp word
    obtain ⟨bb,yy⟩ := (prod.prefixEq _ _ _ _ _ _ _ ab' ay' ab ay dw).mp aa
    obtain ⟨ll,hh⟩ := (prod.prefixEq _ _ _ _ _ _ _ bl' bh' bl bh dw).mp bb
    obtain ⟨na,nb⟩ := full.keep _ _ _ _ _ _ _ sA' sB' sA sB dw ss
    exact ⟨D',T',Y',A',B',(typed chart.fn lD').2,(typed chart.fn hT').2,(typed chart.fn yY').2,
      (typed full.graphs.1 sA').2,(typed full.graphs.2 sB').2,
      (chart.openCylinder H hw num bank lD' dx d).mpr ⟨l,lD,ll⟩,
      (chart.openCylinder H hw num bank hT' tx d).mpr ⟨h,hT,hh⟩,
      (chart.openCylinder H hw num bank yY' yx d).mpr ⟨y,yY,yy⟩,na,nb,pre,wing,centre⟩
  refine (spec x).mpr ⟨gx,a',s,b,y,l,h,D,T,Y,A,B,xa,xs,ab,ay,bl,bh,lD,hT,yY,sA,sB,
    chart.belowLimit H hw num bank yx ax ?_,⟨?_,?_⟩,?_⟩
  · intro d dw
    obtain ⟨_,_,Y',A',_,_,_,yx',ax',_,_,_,ny,na,_,pre,_⟩ := hit d dw
    exact ⟨Y',A',yx',ax',ny,na,pre⟩
  · intro m n slot
    apply chart.linkLimit H hw num bank ki dx ax
    intro d dw
    obtain ⟨D',_,_,A',_,dx',_,_,ax',_,nd,_,_,na,_,_,wing,_⟩ := hit d dw
    exact ⟨D',A',dx',ax',nd,na,wing.1 m n slot⟩
  · intro m n slot
    apply chart.linkLimit H hw num bank ij dx ax
    intro d dw
    obtain ⟨D',_,_,A',_,dx',_,_,ax',_,nd,_,_,na,_,_,wing,_⟩ := hit d dw
    exact ⟨D',A',dx',ax',nd,na,wing.2 m n slot⟩
  intro m n g mg inc no
  apply chart.linkLimit H hw num bank ki bx tx
  intro d dw
  obtain ⟨_,T',_,_,B',_,tx',_,_,bx',_,nt,_,_,nb,_,_,centre⟩ := hit d dw
  exact ⟨B',T',bx',tx',nb,nt,centre m n g mg inc no⟩

#print axioms freeCodes
#print axioms PhysicalChart.linkLimit
#print axioms FreeCodes.closed
end IU4102.Native
