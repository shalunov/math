import Proper872
import Shell872

/-! Budget comparison at a fixed finite window. No counting of external elements. -/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- The archived finite injection test with the window bank held fixed. -/
def DPrice (k F H : V) : Prop :=
  ∃ P C g, M.Bits k P ∧ M.Cross P F C ∧ M.Injects g C H

/-- Assignments certified by one member of the relation W at an index in [n,m). -/
def DBank (H R W m n F : V) : Prop :=
  ∀ x, M.E x F ↔ M.E x H ∧ ∃ i O, M.E i m ∧ ¬ M.E i n ∧ M.App W i O ∧
    ∀ z, M.E z R → M.Matches x z → M.E z O

namespace Model
variable {M} (h : M.Model) {k p t f g P A B F H R I W m n K : V}
set_option maxHeartbeats 3000000

include h

theorem dprice_iff :
    M.DPrice k F H ↔ ∃ g, M.Injects g (h.prod (h.space k M.two) F) H := by
  constructor
  · rintro ⟨P,C,g,eP,eC,ig⟩
    have ep : P = h.space k M.two := h.ext fun x => (eP _).trans h.space_iff.symm
    have ec : C = h.prod P F := h.ext fun x => (eC _).trans h.prod_iff.symm
    subst C
    subst P
    exact ⟨g,ig⟩
  · rintro ⟨g,ig⟩
    exact ⟨_,_,g,fun _ => h.space_iff,fun _ => h.prod_iff,ig⟩

theorem dbank_exists (H R W m n : V) : ∃ F, M.DBank H R W m n F :=
  h.sep H (fun x => ∃ i O, M.E i m ∧ ¬ M.E i n ∧ M.App W i O ∧
    ∀ z, M.E z R → M.Matches x z → M.E z O) (by unfold Matches; zf_form)

theorem dprice_empty (k H : V) (emptyF : ∀ x, ¬ M.E x F) : M.DPrice k F H := by
  refine h.dprice_iff.mpr ⟨M.zero,⟨fun _ e => (h.empty e).elim,?_⟩,fun _ _ _ e => (h.empty e).elim⟩
  intro x hx
  obtain ⟨_,_,_,e,_⟩ := h.prod_iff.mp hx
  exact (emptyF _ e).elim

theorem dprice_append (fp : M.IsFun p k M.two) (ht : M.E t M.two) :
    ∃ u, M.IsFun u (M.succ k) M.two ∧ M.Sub p u ∧ M.App u k t := by
  let r := fun i v => M.App p i v ∨ (i = k ∧ v = t)
  have tot : ∀ i, M.E i (M.succ k) → ∃ v, M.E v M.two ∧ r i v ∧
      ∀ w, M.E w M.two → r i w → w = v := by
    intro i hi
    rcases h.succ.mp hi with e|rfl
    · obtain ⟨v,hv,pv,uv⟩ := fp.2 _ e
      refine ⟨v,hv,.inl pv,?_⟩
      rintro w _ (pw|⟨rfl,_⟩)
      · exact uv _ pw
      · exact (h.nonmem_self e).elim
    · refine ⟨t,ht,.inr ⟨rfl,rfl⟩,?_⟩
      rintro w _ (pw|⟨_,eq⟩)
      · exact (h.nonmem_self (h.app_mem fp pw).1).elim
      · exact eq
  obtain ⟨u,fu,eu⟩ := h.function _ _ r (by unfold r; zf_form) tot
  refine ⟨u,fu,?_,(eu _ _).mpr ⟨h.ord_next,ht,.inr ⟨rfl,rfl⟩⟩⟩
  intro z hz
  obtain ⟨i,v,hi,hv,rfl⟩ := fp.1 _ hz
  exact (eu _ _).mpr ⟨h.succ.mpr (.inl hi),hv,.inl hz⟩

theorem dprice_sub_eq {x y X Y : V} (fx : M.IsFun x X M.two) (fy : M.IsFun y X M.two)
    (fg : M.IsFun g Y M.two) (sx : M.Sub x g) (sy : M.Sub y g) : x = y := by
  apply h.fun_ext fx fy
  intro i hi v av
  obtain ⟨w,_,aw,_⟩ := fy.2 _ hi
  obtain rfl := h.app_unique fg (show M.App g i v from sx _ av) (show M.App g i w from sy _ aw)
  exact aw

theorem dprice_append_eq {u v : V}
    (fu : M.IsFun u (M.succ k) M.two) (fv : M.IsFun v (M.succ k) M.two)
    (fp : M.IsFun p k M.two) (su : M.Sub p u) (sv : M.Sub p v)
    (au : M.App u k t) (av : M.App v k t) : u = v := by
  apply h.fun_ext fu fv
  intro i hi w uw
  rcases h.succ.mp hi with e|rfl
  · obtain ⟨a,_,pa,_⟩ := fp.2 _ e
    obtain rfl := h.app_unique fu uw (show M.App u i a from su _ pa)
    exact sv _ pa
  · exact h.app_unique fu au uw ▸ av

end Model
end IU872.ZF.Ops
