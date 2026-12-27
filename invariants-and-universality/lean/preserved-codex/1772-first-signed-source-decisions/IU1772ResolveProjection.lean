import IU1772ResolveUpper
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

def upperFilter (P Q : InternalForcing M) (G : Set P.Conditions) : Set Q.Conditions :=
  {q | ∃ p ∈ G, ∃ b, p.val = pair q.val b}

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

local notation "Top₀" => upper d₀ lbl
include lbl

theorem top_part (p : (P₀).Conditions) :
    ∃ q : (Top₀).Conditions, ∃ b, p.val = pair q.val b := by
  obtain ⟨a,am,f,fm,b,_,g,_,eq,u,_⟩ := (d₀.site_iff hi lbl).mp p.property
  exact ⟨⟨_,(top_iff d₀ lbl).mpr ⟨am,fm,u⟩⟩,_,eq⟩

theorem top_mono {p q : (P₀).Conditions} {r s : (Top₀).Conditions}
    (k : (P₀).le p q) (ep : p.val = pair r.val b) (eq : q.val = pair s.val c) :
    (Top₀).le r s := by
  obtain ⟨_,_,l⟩ := (d₀.order_iff hi lbl).mp k
  obtain ⟨a,am,f,fm,_,_,_,_,h,u,um,g,gm,_,_,_,_,h',l',_⟩ := l
  have a' := (pair_inj.mp (ep.symm.trans h)).1
  have b' := (pair_inj.mp (eq.symm.trans h')).1
  exact rel_pair.mpr ⟨r.property,s.property,by
    rw [a',b']
    exact (cmp_iff am fm um gm).mpr l'⟩

theorem top_lift (p : (P₀).Conditions) (r s : (Top₀).Conditions)
    (ep : p.val = pair r.val b) (k : (Top₀).le s r) :
    ∃ q : (P₀).Conditions, (P₀).le q p ∧ q.val = pair s.val b := by
  obtain ⟨a,am,f,fm,c,cm,g,gm,h,u,l,sub⟩ := (d₀.site_iff hi lbl).mp p.property
  obtain ⟨eq,rfl⟩ := pair_inj.mp (ep.symm.trans h)
  obtain ⟨d,_,v,_,e',_⟩ := mem_pairSep.mp s.property
  have top : pair d v ∈ (Top₀).carrier := e' ▸ s.property
  obtain ⟨dm,vm,m⟩ := (top_iff d₀ lbl).mp top
  unfold InternalForcing.le at k
  rw [e',eq] at k
  have lock := (top_order d₀ lbl top ((top_iff d₀ lbl).mpr ⟨am,fm,u⟩)).mp k
  have q : Prep M n t e (pack d v c g) :=
    rows_iff.mpr ⟨dm,vm,cm,gm,m,l,fun _ k => lock.2.1 (sub k)⟩
  refine ⟨⟨_,(d₀.site_iff hi lbl).mpr q⟩,
    (d₀.order_iff hi lbl).mpr ⟨q,(d₀.site_iff hi lbl).mp p.property,?_⟩,by rw [e']; rfl⟩
  rw [h]
  exact rows_iff.mpr ⟨dm,vm,cm,gm,rows_iff.mpr ⟨am,fm,cm,gm,lock,Lock.refl⟩⟩

theorem upper_generic {G : Set (P₀).Conditions} (gr : Generic P₀ G) :
    Generic Top₀ (upperFilter P₀ Top₀ G) := by
  constructor
  · obtain ⟨p,k⟩ := gr.nonempty
    obtain ⟨q,h⟩ := top_part d₀ hi lbl p
    exact ⟨q,p,k,h⟩
  · rintro r s ⟨p,hp,b,ep⟩ ⟨q,hq,c,eq⟩
    obtain ⟨v,hv,k,l⟩ := gr.directed hp hq
    obtain ⟨u,m,ev⟩ := top_part d₀ hi lbl v
    exact ⟨u,⟨v,hv,_,ev⟩,top_mono d₀ hi lbl k ev ep,top_mono d₀ hi lbl l ev eq⟩
  · rintro r s ⟨p,hp,b,ep⟩ rs
    obtain ⟨a,am,f,fm,c,cm,g,gm,h,u,_,_⟩ := (d₀.site_iff hi lbl).mp p.property
    have eq := (pair_inj.mp (ep.symm.trans h)).1
    obtain ⟨d,_,v,_,e',_⟩ := mem_pairSep.mp s.property
    have top : pair d v ∈ (Top₀).carrier := e' ▸ s.property
    obtain ⟨dm,vm,m⟩ := (top_iff d₀ lbl).mp top
    unfold InternalForcing.le at rs
    rw [eq,e'] at rs
    have k := (top_order d₀ lbl ((top_iff d₀ lbl).mpr ⟨am,fm,u⟩) top).mp rs
    have em := empty_mem d₀.space d₀.dom
    have low : Tier M e t n ∅ ∅ := (rows_iff.mp (d₀.vacancies hi lbl).1).2.2.2.2.2.1
    have q : Prep M n t e (pack d v ∅ ∅) :=
      rows_iff.mpr ⟨dm,vm,em,em,m,low,fun _ k => (notMem_empty _ k).elim⟩
    refine ⟨⟨_,(d₀.site_iff hi lbl).mpr q⟩,gr.upward hp
      ((d₀.order_iff hi lbl).mpr ⟨(d₀.site_iff hi lbl).mp p.property,q,?_⟩),pair ∅ ∅,?_⟩
    · rw [h]
      exact rows_iff.mpr ⟨am,fm,cm,gm,rows_iff.mpr ⟨dm,vm,em,em,k,
        fun _ z => (notMem_empty _ z).elim,fun _ z => (notMem_empty _ z).elim,
        fun _ z => (notMem_empty _ z).elim⟩⟩
    rw [e']
    rfl
  intro A am _ dense
  have W := d₀.space
  have v := two am d₀.dom
  obtain ⟨Y,ym,read⟩ := select W (P₀).carrier_mem v
    (splitTest W input (fun _ x _ => x ∈ A) (Test.mem Slot.new.up (parameter v 0).up.up))
  have step (p : (P₀).Conditions) : ∃ q, (P₀).le q p ∧ q.val ∈ Y := by
    obtain ⟨r,b,ep⟩ := top_part d₀ hi lbl p
    obtain ⟨s,l,u⟩ := dense r
    obtain ⟨q,k,eq⟩ := top_lift d₀ hi lbl p r s ep l
    obtain ⟨_,_,_,_,c,cm,g,gm,h,_⟩ := (d₀.site_iff hi lbl).mp p.property
    have eb := (pair_inj.mp (ep.symm.trans h)).2
    exact ⟨q,k,(read _).mpr ⟨q.property,_,W.down am u,b,eb.symm ▸ W.pairing cm gm,eq,u⟩⟩
  obtain ⟨q,gq,m⟩ := gr.meets ym (fun _ k => ((read _).mp k).1) step
  obtain ⟨r,b,eq⟩ := top_part d₀ hi lbl q
  have l := ((read _).mp m).2
  rw [eq] at l
  exact ⟨r,⟨q,gq,b,eq⟩,(split_iff.mp l).2.2⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
