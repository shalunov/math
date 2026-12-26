import IU4102GeometryTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def encodedMaskF (w E r f g U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (.mem 0 (w+1))
    (maskAtF (E+1) (r+1) (f+1) (g+1) 0)))

theorem encodedMaskS (s : Nat → V) (w E r f g U : Nat) :
    sat (encodedMaskF w E r f g U) s ↔ EncodedMask (s w) (s E) (s r) (s f) (s g) (s U) := by
  simp only [encodedMaskF,EncodedMask,sat,iffS,andS,maskAtS,push]

def LogicalMaskAt (w E j Slots prev k U : V) : Prop :=
  ∃ x, val Slots k x ∧ EncodedMask w E j x prev U

def logicalMaskAtF (w E j Slots prev k U : Nat) : F :=
  ex (both (valF (Slots+1) (k+1) 0)
    (encodedMaskF (w+1) (E+1) (j+1) 0 (prev+1) (U+1)))

theorem logicalMaskAtS (s : Nat → V) (w E j Slots prev k U : Nat) :
    sat (logicalMaskAtF w E j Slots prev k U) s ↔ LogicalMaskAt
      (s w) (s E) (s j) (s Slots) (s prev) (s k) (s U) := by
  simp only [logicalMaskAtF,LogicalMaskAt,exS,andS,valS,encodedMaskS,push]

def LogicalMaskBank (w E j Slots prev K : V) : Prop :=
  graph K (el w) (fun S => sub S w) ∧
    ∀ k U, val K k U ↔ k ∈ w ∧ LogicalMaskAt w E j Slots prev k U

def logicalMaskBankF (w E j Slots prev K : Nat) : F :=
  both (maskGraphF w K) <| .all <| .all <| iffF (valF (K+2) 1 0)
    (both (.mem 1 (w+2)) (logicalMaskAtF (w+2) (E+2) (j+2) (Slots+2) (prev+2) 1 0))

theorem logicalMaskBankS (s : Nat → V) (w E j Slots prev K : Nat) :
    sat (logicalMaskBankF w E j Slots prev K) s ↔ LogicalMaskBank
      (s w) (s E) (s j) (s Slots) (s prev) (s K) := by
  simp only [logicalMaskBankF,LogicalMaskBank,andS,maskGraphS,sat,iffS,valS,logicalMaskAtS,push]

/-- The logical roster is not itself a raw payload. This internal
Replacement graph turns every actual logical successor symbol into
the literal edge mask on the already established physical predecessor
roster, including empty or repeated member sets. -/
theorem actualLogicalMaskBank (H : ZF V) {w C E j i Slots prev : V}
    (gS : RankedRoster w C i Slots) :
    ∃ K, LogicalMaskBank w E j Slots prev K := by
  refine makeGraph H ⟨w,fun _ => Iff.rfl⟩ (LogicalMaskAt w E j Slots prev)
    (ex (both (pairF 1 2 0) (logicalMaskAtF 3 4 5 6 7 2 0)))
    (push w (push E (push j (push Slots fun _ => prev))))
    (by intros; simp only [exS,andS,pairS,logicalMaskAtS,push]) ?_ ?_
  · rintro _ _ _ ⟨_,_,h⟩
    exact fun y hy => ((h y).mp hy).1
  · intro k kw
    obtain ⟨x,kx⟩ := total gS kw
    obtain ⟨U,hU⟩ := actualSuccessorMask H w E j x prev
    refine ⟨U,fun V' => ⟨?_,fun e => ⟨x,kx,e.symm ▸ hU⟩⟩⟩
    rintro ⟨x',kx',hV⟩
    have e := unique gS kx' kx
    subst x'
    exact ext H fun n => (hV n).trans (hU n).symm

theorem actualLogicalMaskRead {w C E j i Slots prev K k x U : V}
    (gS : RankedRoster w C i Slots) (mask : LogicalMaskBank w E j Slots prev K)
    (kx : val Slots k x) (kU : val K k U) : EncodedMask w E j x prev U := by
  obtain ⟨_,y,ky,e⟩ := (mask.2 k U).mp kU
  exact (unique gS ky kx) ▸ e

theorem actualSymbolChildKernel (H : ZF V)
    {w a L A C E Q M P R S i j k l g h d D T U V' prev prev' x y x' y' : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (sj : succ j i) (A' : fam A (fun r => le r a))
    (typeA : ∀ r z, val A r z → row C r z)
    (spec : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (pl : ParentPlan w j P) (hR : fam R (el i)) (hS : fam S (el i))
    (rg : ∀ r f, val R r f → RankedRoster w C r f) (sg : ∀ r f, val S r f → RankedRoster w C r f)
    (one : ∀ r s n n', ParentCoord P k r n → ParentCoord P l s n' → r = s)
    (tag : BinaryRankTags C E j g h)
    (gd : graph D (el w) (fun mask => sub mask w))
    (gt : graph T (el w) (fun mask => sub mask w))
    (pr : RankedRoster w C j prev) (ps : RankedRoster w C j prev')
    (zx : RankedRoster w C j x) (zy : RankedRoster w C j y)
    (ku : val D k U) (lv : val T l V')
    (mu : EncodedMask w E j x prev U) (mv : EncodedMask w E j y prev' V')
    (cover : RosterCovers E j x prev) (cover' : RosterCovers E j y prev')
    (xx : AddressSlotOutput w C j M P R D prev g h d k x')
    (yy : AddressSlotOutput w C j M P S T prev' g h d l y') :
    rel E i x' y' ↔ rel E i x y ∧ ParentKernel E P R S k l := by
  have r := actualSuccessorSlotKernel H hw ha lad tw ia sj A' typeA spec pl hR hS rg sg one
    tag gd gt pr ps ku lv xx yy
  have ji : le j a := .inl (subOfLe ha ia j (succMem sj))
  have l := successorMaskExact H ha lad tw ji pr ps mu mv cover cover'
  have r' := successorMaskExact H ha lad tw ji ps pr mv mu cover' cover
  exact r.trans ⟨fun ⟨t,s,p⟩ => ⟨(successorRosterKernel H tw ia sj zx zy).mpr ⟨l.mp t,r'.mp s⟩,p⟩,
    fun ⟨c,p⟩ => ⟨l.mpr ((successorRosterKernel H tw ia sj zx zy).mp c).1,
      r'.mpr ((successorRosterKernel H tw ia sj zx zy).mp c).2,p⟩⟩

end IU4102.Native
