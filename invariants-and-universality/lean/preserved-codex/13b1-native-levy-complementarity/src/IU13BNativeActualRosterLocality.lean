import IU13BNativeNumberedRosterLocality

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- No new order is picked for the same finite roster. Its actual
KB restriction is literally the same internal set. -/
theorem passing_numbered_kb_cut_eq {Q Q' R R' d j A A' B B' : M.obj}
    (r : M.Rel Q Q R (KBLtWord M)) (r' : M.Rel Q' Q' R' (KBLtWord M))
    (nc : NumberCut M Q d j A) (nc' : NumberCut M Q' d j A')
    (oc : OrderCut M R A B) (oc' : OrderCut M R' A' B') (sameA : A = A') : B = B' := by
  subst A'
  apply M.laws.ext
  intro x
  refine (oc x).trans (Iff.trans ?_ (oc' x).symm)
  exact exists_congr fun a => exists_congr fun b =>
    and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun _ =>
      (r.2 _ _ ((nc _).mp ha).1 ((nc _).mp hb).1).trans (r'.2 _ _ ((nc' _).mp ha).1 ((nc' _).mp hb).1).symm

/-- The internal modulus graph gives equality of the exact raw finite
roster and canonical KB restriction on arbitrary receiving-model
visible inputs that agree below it. Fixed overwrite-template and
certificate parameters are unchanged on both sides. -/
theorem actual_passing_roster_locality {F d π i : M.obj}
    (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) :
    ∃ H, M.Map H M.omega M.omega ∧
      ∀ (E : ZFCModel.{0}) (e : Inclusion M E)
        (q T m n b j u v u' v' Q Q' R R' A A' B B' : E.obj), E.mem j E.omega →
        PassingWords E (e.j F) (e.j π) (e.j i) q T m n u v b Q →
        PassingWords E (e.j F) (e.j π) (e.j i) q T m n u' v' b Q' →
        E.Rel Q Q R (KBLtWord E) → E.Rel Q' Q' R' (KBLtWord E) →
        NumberCut E Q (e.j d) j A → NumberCut E Q' (e.j d) j A' →
        OrderCut E R A B → OrderCut E R' A' B' →
        same E (E.app (e.j H) j) u u' → same E (E.app (e.j H) j) v v' →
        A = A' ∧ B = B' := by
  obtain ⟨H,hm,h⟩ := actual_numbered_roster_window_map (i := i) w dm di grid
  refine ⟨H,hm,?_⟩
  intro E e q T m n b j u v u' v' Q Q' R R' A A' B B' jw p p' rr rr' nc nc' oc oc' su sv
  have win := ((actual_numbered_roster_window_map_check e grid hm h).2 j jw).1
  have eq := passing_numbered_roster_eq win p p' nc nc' su sv
  exact ⟨eq,passing_numbered_kb_cut_eq rr rr' nc nc' oc oc' eq⟩

end IU13B1.NativeProjection

