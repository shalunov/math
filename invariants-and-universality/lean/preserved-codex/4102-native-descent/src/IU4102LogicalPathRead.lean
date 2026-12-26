import IU4102CanonicalUnfoldedBank
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The actual finite local datum used by a path step. Every output
class is obtained from the scheduled digit and the known physical
previous roster. The coverage condition is on this earlier roster,
not a proposed equality of completed paths. -/
structure LogicalRungRead (w L W C E D J i p n r x : V) : Prop where
  data : ∃ j b raw U Slots prev digit,
    rel L i n r ∧ succ j r ∧ val W r b ∧
    val D r raw ∧ val J j prev ∧ RankedRoster w C j prev ∧
    RankedRoster w C r Slots ∧ val p n digit ∧ val Slots digit x ∧
    ChildMaskGraph w b U n raw ∧ LogicalMaskBank w E j Slots prev U ∧
    RosterCovers E j x prev

theorem actualLogicalRungMask (H : ZF V)
    {w L W C E D J i p n r x : V} (hw : omega w)
    (words : PhysicalWordBank w L i W) (path : maps p w w)
    (nw : n ∈ w) (read' : LogicalRungRead w L W C E D J i p n r x) :
    ∃ j k raw prev mask, succ j r ∧ PhysicalLocation w L W i p n r k ∧
      val D r raw ∧ val J j prev ∧ RankedRoster w C j prev ∧
      row C r x ∧ val raw k mask ∧ EncodedMask w E j x prev mask ∧ RosterCovers E j x prev := by
  obtain ⟨j,b,raw,U,Slots,prev,digit,nr,sj,rb,rd,jp,gp,gs,nd,dx,hraw,mU,c⟩ := read'.data
  have dw := (typed gs dx).1
  obtain ⟨ell,ellw,se⟩ := hw.1.2 n nw
  obtain ⟨t,pt⟩ := pastExists H p ell
  obtain ⟨b',rb',gb⟩ := words.wordSlots n r ell nr se
  have e := words.distinct r b' b rb' rb
  subst b'
  have gp' : maps t ell w := pastMaps path ((omegaOrd H hw).1 ell ellw) pt
  obtain ⟨k,tk⟩ := total gb gp'
  obtain ⟨mask,dm⟩ := total mU.1 dw
  exact ⟨j,k,raw,prev,mask,sj,⟨t,b,nr,⟨ell,ellw,se,pt⟩,rb,tk⟩,rd,jp,gp,(typed gs dx).2,
    childMaskAtPhysicalWord gb tk hraw ((valPast pt).mpr ⟨succMem se,nd⟩) dm,
    actualLogicalMaskRead gs mU dx dm,c⟩

/-- Two genuine logical messages agree at a rung iff their literal
raw masks do, even when the earlier roster enumerations differ. -/
theorem actualLogicalRungKernel (H : ZF V)
    {w a L W C E Q D D' J J' i p q n r x y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (words : PhysicalWordBank w L i W) (ra : le r a) (nw : n ∈ w)
    (gp : maps p w w) (gq : maps q w w)
    (D0 : RawAddressData w a D) (D1 : RawAddressData w a D')
    (hJ : fam J (el a)) (hJ' : fam J' (el a))
    (left : LogicalRungRead w L W C E D J i p n r x)
    (right : LogicalRungRead w L W C E D' J' i q n r y) :
    RawMaskAgreeAt w L W E D D' J J' i p q n ↔ rel E r x y := by
  obtain ⟨j,k,S,prev,U,sj,pk,rS,jp,gp₀,cx,kU,eU,hU⟩ := actualLogicalRungMask H hw words gp nw left
  obtain ⟨j',l,T,prev',V',sj',ql,rT,jp',gp₁,cy,lV,eV,hV⟩ := actualLogicalRungMask H hw words gq nw right
  have e := succUniq H sj' sj
  subst j'
  have ja := show le j a from .inl (subOfLe ha ra j (succMem sj))
  exact (rawMaskAgreeAtExact H hw lad words D0 D1 hJ hJ' sj pk ql rS rT jp jp' kU lV).trans
    ((and_congr (successorMaskExact H ha lad tw ja gp₀ gp₁ eU eV hU hV)
      (successorMaskExact H ha lad tw ja gp₁ gp₀ eV eU hV hU)).trans
      (successorRosterKernel H tw ra sj ((successorDiagramRow H tw ra sj x).mp cx)
        ((successorDiagramRow H tw ra sj y).mp cy)).symm)

end IU4102.Native
