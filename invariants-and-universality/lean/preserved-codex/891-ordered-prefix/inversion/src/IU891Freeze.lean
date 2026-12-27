import IU891Inversion
import IU862NativeNoFree

/-! Freeze a degree, then take one fixed real from its internally countable
lower cone. No enumeration of the model in the ambient universe is used. -/
open IU16410 IU823FO IU881 IU862.Native Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}} {X U : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

theorem freeze_index (ad : AD M) (u : IU882.Ultra M X U)
    {P : N M → M.obj → Prop} (d : EnumDef M P)
    (range : Almost M U (CodeRange P)) :
    ∃ i, Almost M U (P i) := by
  obtain ⟨g,mg,eq⟩ := shifted_index_graph d X
  obtain ⟨W,w,push⟩ := IU882.push_along u mg
  have pt : ∃ a, M.mem (M.pair a a) W := by
    apply Classical.byContradiction
    intro neg
    exact no_free_omega_of_ad ad W w ((pointFree_iff_no_singleton w).mpr
      (fun a h => neg ⟨a,h⟩))
  obtain ⟨a,ha⟩ := pt
  have constant : IU882.Big M U (fun x => read M g x = a) := by
    apply (IU882.big_pull u w mg push ((V.root M).eq (V.const a))).mp
    exact ⟨_,ha,fun _ h => ((M.pair_spec _ _ _).mp h).elim id id⟩
  have both : IU882.Big M U (fun x => CodeRange P x ∧ read M g x = a) :=
    u.combine range constant (fun _ _ => And.intro)
  obtain ⟨x,hx,k,e⟩ := u.witness both
  obtain ⟨n,_,hn⟩ := shifted_index_on_range d k
  refine ⟨n,u.mono both (q:=P n) ?_⟩
  rintro y hy ⟨h,f⟩
  obtain ⟨m,hm,j⟩ := shifted_index_on_range d h
  have t : ShiftedIndex P y = ShiftedIndex P x :=
    N.ext ((eq y hy).symm.trans (f.trans (e.symm.trans (eq x hx))))
  obtain rfl := injS (j.symm.trans (t.trans hn))
  exact hm.1

def SharedOutside (b : Real M) (d e : M.obj) :=
  ∃ v : Real M, below M (degree v) d ∧ below M (degree v) e ∧ ¬ TLe v b

theorem sharedD {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj}
    (b : Real M) (u : V A f) (v : V A g) :
    D A (fun a => SharedOutside b (f a) (g a)) := by
  apply D.exR
  have y := RV.view (V.last A)
  exact (belowD (V.degree y) u.up).and
    ((belowD (V.degree y) v.up).and (D.TLe y (RV.const b)).neg)

theorem freeze_real (ad : AD M) (u : IU882.Ultra M (degrees M) U)
    (x b : Real M) (g : Almost M U (SharedOutside b (degree x))) :
    ∃ v : Real M, ¬ TLe v b ∧ Almost M U (fun e => below M (degree v) e) := by
  let P := fun (i : N M) e =>
    ¬ TLe (downReal M x i) b ∧ below M (degree (downReal M x i)) e
  have d : EnumDef M P := by
    intro Γ A i y hi hy
    have r := downV (RV.const x) hi
    exact (D.TLe r (RV.const b)).neg.and (belowD (V.degree r) hy)
  have range : Almost M U (CodeRange P) := by
    apply u.mono (p:=SharedOutside b (degree x)) (q:=CodeRange P) g
    rintro e _ ⟨v,h,k,bad⟩
    obtain ⟨i,t⟩ := down_surj ((below_deg _ _).mp h)
    exact ⟨i,by unfold P; rw [t]; exact ⟨bad,k⟩⟩
  obtain ⟨i,r⟩ := freeze_index ad u d range
  obtain ⟨_,_,h,_⟩ := u.witness (p:=P i) r
  exact ⟨_,h,u.mono (p:=P i) r (fun _ _ => And.right)⟩

end IU891
