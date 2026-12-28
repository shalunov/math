import IU4102LockedRows
import IU4102LockedLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p u v k i j c l A B Y Z P c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ : V}

/-- Keep the whole wing below l, the middle below i, and the
middle links at i whose lower endpoint is incident. -/
def Frozen (w i c l A B Y Z : V) : Prop :=
  RawBelow A Y l ∧ RawBelow B Z i ∧
    ∀ m t, m ∈ w → Incident c t → (LinkBit B i m t ↔ LinkBit Z i m t)

def frozenF (w i c l A B Y Z : Nat) : F :=
  both (rawBelowF A Y l) (both (rawBelowF B Z i)
    (.all (.all (.imp (.mem 1 (w+2)) (.imp (incidentF (c+2) 0)
      (iffF (linkBitF (B+2) (i+2) 1 0) (linkBitF (Z+2) (i+2) 1 0)))))))

theorem frozenS (s : Nat → V) (w i c l A B Y Z : Nat) :
    sat (frozenF w i c l A B Y Z) s ↔
    Frozen (s w) (s i) (s c) (s l) (s A) (s B) (s Y) (s Z) := by
  simp only [frozenF,Frozen,andS,rawBelowS,sat,incidentS,iffS,linkBitS,push]

theorem Frozen.symm (same : Frozen w i c l A B Y Z) : Frozen w i c l Y Z A B :=
  ⟨fun r h f => (same.1 r h f).symm,fun r h f => (same.2.1 r h f).symm,
    fun m t mw inc => (same.2.2 m t mw inc).symm⟩

def FrozenCodes (w i c l u v V₀ V₁ P : V) : Prop :=
  ∀ r, r ∈ P ↔ maps r w w ∧ ∃ s t A B Y Z,
    val u r s ∧ val v r t ∧ val V₀ s A ∧ val V₁ s B ∧
    val V₀ t Y ∧ val V₁ t Z ∧ Frozen w i c l A B Y Z

theorem frozenCodes (H : ZF V) (w i c l u v V₀ V₁ : V) :
    ∃ P, FrozenCodes w i c l u v V₀ V₁ P := by
  obtain ⟨S,gs⟩ := graphSpace H w w
  obtain ⟨P,spec⟩ := sep H S (fun r => ∃ s t A B Y Z,
    val u r s ∧ val v r t ∧ val V₀ s A ∧ val V₁ s B ∧
    val V₀ t Y ∧ val V₁ t Z ∧ Frozen w i c l A B Y Z)
    (ex (ex (ex (ex (ex (ex (both (valF 11 6 5) (both (valF 12 6 4)
      (both (valF 13 5 3) (both (valF 14 5 2) (both (valF 13 4 1)
        (both (valF 14 4 0) (frozenF 7 8 9 10 3 2 1 0)))))))))))))
    (push w (push i (push c (push l (push u (push v (push V₀ fun _ => V₁)))))))
    (by intro; simp only [exS,andS,valS,frozenS,push])
  exact ⟨P,fun r => (spec r).trans (and_congr (gs r) Iff.rfl)⟩

theorem FrozenCodes.swap (spec : FrozenCodes w i c l u v V₀ V₁ P) :
    FrozenCodes w i c l v u V₀ V₁ P := by
  intro r
  rw [spec]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨s,t,A,B,Y,Z,rs,rt,sa,sb,ty,tz,h⟩ <;>
    exact ⟨t,s,Y,Z,A,B,rt,rs,ty,tz,sa,sb,h.symm⟩

theorem FrozenCodes.closed (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ia : i ∈ a) (spec : FrozenCodes w i c₀ l u v V₀ V₁ P) :
    ClosedCodes w P := by
  refine ⟨fun r rp => ((spec r).mp rp).1,?_⟩
  intro r gr approx
  obtain ⟨s,rs⟩ := total prod.fst gr
  obtain ⟨t,rt⟩ := total prod.snd gr
  obtain ⟨A,sa⟩ := total full.graphs.1 (typed prod.fst rs).2
  obtain ⟨B,sb⟩ := total full.graphs.2 (typed prod.fst rs).2
  obtain ⟨Y,ty⟩ := total full.graphs.1 (typed prod.snd rt).2
  obtain ⟨Z,tz⟩ := total full.graphs.2 (typed prod.snd rt).2
  have hit (d : V) (dw : d ∈ w) : ∃ A' B' Y' Z',
      A' ∈ X ∧ B' ∈ X ∧ Y' ∈ X ∧ Z' ∈ X ∧
      Near w I z o N d A' A ∧ Near w I z o N d B' B ∧
      Near w I z o N d Y' Y ∧ Near w I z o N d Z' Z ∧ Frozen w i c₀ l A' B' Y' Z' := by
    obtain ⟨r',rp,word⟩ := approx d dw
    obtain ⟨_,s',t',A',B',Y',Z',rs',rt',sa',sb',ty',tz',h⟩ := (spec r').mp rp
    obtain ⟨ss,tt⟩ := (prod.prefixEq _ _ _ _ _ _ _ rs' rt' rs rt dw).mp word
    obtain ⟨na,nb⟩ := full.keep _ _ _ _ _ _ _ sa' sb' sa sb dw ss
    obtain ⟨ny,nz⟩ := full.keep _ _ _ _ _ _ _ ty' tz' ty tz dw tt
    exact ⟨A',B',Y',Z',(typed full.graphs.1 sa').2,(typed full.graphs.2 sb').2,
      (typed full.graphs.1 ty').2,(typed full.graphs.2 tz').2,na,nb,ny,nz,h⟩
  have bx := (typed full.graphs.2 sb).2
  have zx := (typed full.graphs.2 tz).2
  refine (spec r).mpr ⟨gr,s,t,A,B,Y,Z,rs,rt,sa,sb,ty,tz,
    chart.belowLimit H hw num bank (typed full.graphs.1 sa).2 (typed full.graphs.1 ty).2 ?_,
    chart.belowLimit H hw num bank bx zx ?_,?_⟩
  · intro d dw
    obtain ⟨A',_,Y',_,ax,_,yx,_,na,_,ny,_,h⟩ := hit d dw
    exact ⟨A',Y',ax,yx,na,ny,h.1⟩
  · intro d dw
    obtain ⟨_,B',_,Z',_,bx',_,zx',_,nb,_,nz,h⟩ := hit d dw
    exact ⟨B',Z',bx',zx',nb,nz,h.2.1⟩
  intro m n mw inc
  have rb := (chart.space _).mp bx
  have rz := (chart.space _).mp zx
  by_cases nw : n ∈ w
  · obtain ⟨q,pos⟩ := bank.position H hw num ia mw nw
    obtain ⟨d,dw,qd⟩ := hw.1.2 _ (pos.extent bank).1
    obtain ⟨_,_,_,_,_,bx',_,zx',_,nb,_,nz,h⟩ := hit d dw
    exact (nb.keepsLink ((chart.space _).mp bx') rb bank ki (succMem qd) pos).symm.trans
      ((h.2.2 m n mw inc).trans
        (nz.keepsLink ((chart.space _).mp zx') rz bank ki (succMem qd) pos))
  have miss {D : V} (raw : RawAddressData w a D) : ¬ LinkBit D i m n := by
    rintro ⟨_,⟨_,df,mx⟩,nx⟩
    exact nw ((typed (raw.roster df) mx).2.2.1 _ ki _ nx)
  exact iff_of_false (miss rb) (miss rz)

#print axioms frozenS
#print axioms Frozen.symm
#print axioms frozenCodes
#print axioms FrozenCodes.swap
#print axioms FrozenCodes.closed
end IU4102.Native
