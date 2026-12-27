import IU1772ResolvePosition
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

/- A sufficient property of the individual successor members of a
given sequence name. No existence assumption about this name. -/
def Successors (N t H : ZFSet.{u}) :=
  ∀ g ∈ t, ∀ s ∈ t, Step g s → ∃ h ∈ N, pair s h ∈ H ∧ g ∈ h ∧
    ∃ z ∈ t, (∀ v ∈ t, v ∈ z ↔ v ∈ h) ∧
      ∀ j ∈ g, ∀ r ∈ t, Step j r → ∀ w ∈ t, TraceAt N t H r w → w ∈ h

theorem rising {N : ZFSet.{u}} (W : Space M) (ht : t ∈ M) (ot : OrdinalSet t)
    (hn : n ∈ M) (on' : OrdinalSet n) (ps : Positions M n t f)
    (succ : Successors N t H) (hx : x ∈ t) :
    RisingTraces M N n t H x := by
  have point (k) (hk : k ∈ n) :
      ∃ z ∈ t, x ∈ z ∧ ∃ g ∈ t, pair g (pair x k) ∈ f ∧
        ∃ s ∈ t, Index M n t x s ∧ Step g s ∧ TraceAt N t H s z ∧
          ∀ j ∈ g, ∀ r ∈ t, Step j r → ∀ w ∈ t, TraceAt N t H r w → w ∈ z := by
    obtain ⟨g,gt,m,s,st,l,ix,xs⟩ := ps.2.2 _ hx _ hk
    obtain ⟨u,um,e,b,z,zt,a,r⟩ := succ g gt s st l
    have gz := (a _ gt).mpr b
    have xz : x ∈ z := by
      rcases l.2.2 _ xs with h|h
      · exact ot.2.1 _ zt _ gz _ h
      exact h.symm ▸ gz
    exact ⟨z,zt,xz,g,gt,m,s,st,ix,l,⟨u,um,e,a⟩,fun j k i l p w y tr =>
      (a _ y).mpr (r _ k _ l p _ y tr)⟩
  classical
  choose! z h using point
  refine ⟨z,?_⟩
  intro k hk
  obtain ⟨zt,xz,g,gt,m,s,st,ix,_,tr,a⟩ := h _ hk
  refine ⟨zt,xz,⟨s,st,ix,tr⟩,?_⟩
  intro j jk
  have jn := on'.1 _ hk _ jk
  obtain ⟨wt,_,d,dt,l,r,rt,_,step,w,_⟩ := h _ jn
  have lex : Lex M (pair x j) (pair x k) :=
    (cmp_iff (W.down ht hx) (W.down hn jn) (W.down ht hx) (W.down hn hk)).mpr (.inr ⟨rfl,jk⟩)
  have dg := (ps.2.1 _ dt _ gt _ (pair_mem_prod.mpr ⟨hx,jn⟩)
    _ (pair_mem_prod.mpr ⟨hx,hk⟩) l m).mpr lex
  exact a _ dg _ rt step _ wt w

theorem map_name (P : InternalForcing M) (B : GroundZF M) (ht : t ∈ M) (Z : Code P) :
    ∃ Y : Code P, ∀ G : Set P.Conditions, Generic P G → Y.get G = part t t (Z.get G) := by
  have v := (ground_space P B).prod ht ht
  obtain ⟨F,hm,sub,r⟩ := membership_table P B v Z.inside
  obtain ⟨Y,m⟩ := reify P B v hm sub
  refine ⟨Y,?_⟩
  intro G gen
  apply ZFSet.ext
  intro x
  rw [m gen,part,mem_inter]
  by_cases k : x ∈ prod t t
  · have e := checkName_mem P (B.basic.checkFragment P) (P.down v k)
    have a := ground_atomic_mem P B.basic gen e Z.inside
    rw [val_checkName P G gen.nonempty] at a
    exact (exists_congr fun p => and_congr_right fun _ => r _ k p).trans
      (a.symm.trans (and_iff_left k).symm)
  exact ⟨fun ⟨p,_,l⟩ => (k (pair_mem_prod.mp (sub l)).1).elim,fun h => (k h.2).elim⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
