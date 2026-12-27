import SignedBase1639

/-! Pullback along an open monotone map of forcing posets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

structure OpenMap (P Q : Type) [Preorder P] [Preorder Q] where
  f : P → Q
  mono : Monotone f
  lift : ∀ p q, q ≤ f p → ∃ r ≤ p, f r ≤ q

namespace OpenMap
variable (e : OpenMap P Q)

def pre (a : PosetRO Q) : LowerSet P :=
  ⟨{p | e.f p ∈ roSet a},fun _ _ h => (a : LowerSet Q).lower (e.mono h)⟩

def ro (a : PosetRO Q) : PosetRO P := Heyting.Regular.toRegular (e.pre a)

theorem mem (a : PosetRO Q) (p : P) :
    p ∈ roSet (e.ro a) ↔ e.f p ∈ roSet a := by
  change p ∈ roSet (Heyting.Regular.toRegular (e.pre a)) ↔ _
  rw [show (p ∈ roSet (Heyting.Regular.toRegular (e.pre a))) ↔
    regularize (fun q => e.f q ∈ roSet a) p from lower_mem_double _ _]
  constructor
  · intro h
    apply (regularize_roSet _ _).mp
    intro x hx
    obtain ⟨r,hr,hrx⟩ := e.lift p x hx
    obtain ⟨s,hs,ha⟩ := h r hr
    exact ⟨e.f s,(e.mono hs).trans hrx,ha⟩
  · exact fun h q hq => ⟨q,le_rfl,(a : LowerSet Q).lower (e.mono hq) h⟩

theorem sup {I : Type} (a : I → PosetRO Q) :
    e.ro (⨆ i, a i) = ⨆ i, e.ro (a i) := by
  apply le_antisymm
  · intro p hp
    have h := (roSet_iSup a _).mp ((e.mem _ _).mp hp)
    apply (roSet_iSup _ _).mpr
    intro q hq
    obtain ⟨s,hs,i,hi⟩ := h (e.f q) (e.mono hq)
    obtain ⟨r,hr,hsr⟩ := e.lift q s hs
    exact ⟨r,hr,i,(e.mem _ _).mpr ((a i : LowerSet Q).lower hsr hi)⟩
  · apply iSup_le
    intro i p hp
    exact (e.mem _ _).mpr (le_iSup a i ((e.mem _ _).mp hp))

theorem inf {I : Type} (a : I → PosetRO Q) :
    e.ro (⨅ i, a i) = ⨅ i, e.ro (a i) := by
  apply le_antisymm
  · apply le_iInf
    intro i p hp
    exact (e.mem _ _).mpr ((roSet_iInf _ _).mp ((e.mem _ _).mp hp) i)
  · intro p hp
    exact (e.mem _ _).mpr ((roSet_iInf _ _).mpr fun i =>
      (e.mem _ _).mp ((roSet_iInf _ _).mp hp i))

def hom : CompleteLatticeHom (PosetRO Q) (PosetRO P) where
  toFun := e.ro
  map_sSup' s := by
    rw [sSup_image',sSup_eq_iSup']
    exact e.sup _
  map_sInf' s := by
    rw [sInf_image',sInf_eq_iInf']
    exact e.inf _

theorem hit (a : PosetRO Q) (p : P) :
    condition p ≤ e.hom a ↔ condition (e.f p) ≤ a := by
  rw [condition_le_iff,condition_le_iff]
  exact e.mem _ _

theorem inj (h : Function.Surjective e.f) : Function.Injective e.hom := by
  intro a b he
  have hi (q : Q) : q ∈ roSet a ↔ q ∈ roSet b := by
    obtain ⟨p,rfl⟩ := h q
    exact (e.mem _ _).symm.trans (he ▸ (e.mem b p) : p ∈ roSet (e.hom a) ↔ _)
  exact le_antisymm (fun q => (hi q).mp) (fun q => (hi q).mpr)
end OpenMap

def left (P Q : Type) [Preorder P] [Preorder Q] : OpenMap (P × Q) P :=
  ⟨Prod.fst,fun _ _ h => h.1,fun x p hp => ⟨(p,x.2),⟨hp,le_rfl⟩,le_rfl⟩⟩

def right (P Q : Type) [Preorder P] [Preorder Q] : OpenMap (P × Q) Q :=
  ⟨Prod.snd,fun _ _ h => h.2,fun x q hq => ⟨(x.1,q),⟨le_rfl,hq⟩,le_rfl⟩⟩

abbrev fstB (P Q : Type) [Preorder P] [Preorder Q] := (left P Q).hom
abbrev sndB (P Q : Type) [Preorder P] [Preorder Q] := (right P Q).hom

theorem rectangle (p : P) (q : Q) :
    fstB P Q (condition p) ⊓ sndB P Q (condition q) = condition (p,q) := by
  apply le_antisymm
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := (roSet_inf _ _ _).mp h
    have hx' : condition x ≤ condition p := ((left P Q).hit _ (x,y)).mp
      ((condition_le_iff _ _).mpr hx)
    have hy' : condition y ≤ condition q := ((right P Q).hit _ (x,y)).mp
      ((condition_le_iff _ _).mpr hy)
    apply (regularize_roSet _ _).mp
    rintro ⟨u,v⟩ huv
    obtain ⟨a,ha,hap⟩ := (lower_mem_double (LowerSet.Iic p) x).mp
      ((condition_le_iff _ _).mp hx') u huv.1
    obtain ⟨b,hb,hbq⟩ := (lower_mem_double (LowerSet.Iic q) y).mp
      ((condition_le_iff _ _).mp hy') v huv.2
    exact ⟨(a,b),⟨ha,hb⟩,(condition_le_iff _ _).mp (condition_mono ⟨hap,hbq⟩)⟩
  · exact le_inf (((left P Q).hit _ _).mpr le_rfl) (((right P Q).hit _ _).mpr le_rfl)

end IU1639.NamedGroup.Successive
