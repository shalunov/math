import IU13BNativeMSWeakLabelDomain

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

private def self_inclusion (M : ZFCModel.{0}) : Inclusion M M :=
  ⟨fun x => x,fun _ _ h => h,fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩⟩

private theorem actual_old_order_cut {A R : M.obj} : ∃ B, OrderCut M R A B := by
  obtain ⟨B,h⟩ := M.cut R (M.env A)
    (fun q => ∃ x y, M.mem x (q 1) ∧ M.mem y (q 1) ∧ q 0 = M.ordered x y) (by sets16410)
  change ∀ v, M.mem v B ↔ M.mem v R ∧ ∃ x y, M.mem x A ∧ M.mem y A ∧ v = M.ordered x y at h
  refine ⟨B,fun v => (h v).trans ⟨?_,?_⟩⟩
  · rintro ⟨vr,x,y,ax,ay,e⟩
    have ar : M.mem (M.ordered x y) R := by rw [← e]; exact vr
    exact ⟨x,y,ax,ay,e,ar⟩
  · rintro ⟨x,y,ax,ay,e,r⟩
    have vr : M.mem v R := by rw [e]; exact r
    exact ⟨vr,x,y,ax,ay,e⟩

theorem literal_same_weak_raw_roster_locality {F d π i q T H : M.obj}
    (word : words M F)
    (loc : ∀ (E : ZFCModel.{0}) (e : Inclusion M E)
      (q T m n b j u v u' v' Q Q' R R' A A' B B' : E.obj), E.mem j E.omega →
      PassingWords E (e.j F) (e.j π) (e.j i) q T m n u v b Q →
      PassingWords E (e.j F) (e.j π) (e.j i) q T m n u' v' b Q' →
      E.Rel Q Q R (KBLtWord E) → E.Rel Q' Q' R' (KBLtWord E) →
      NumberCut E Q (e.j d) j A → NumberCut E Q' (e.j d) j A' →
      OrderCut E R A B → OrderCut E R' A' B' →
      same E (E.app (e.j H) j) u u' → same E (E.app (e.j H) j) v v' → A = A' ∧ B = B') :
    WeakRawRosterLocality M F d π i q T H := by
  intro j a a' X X' A A' jw p p' ca ca' eq
  obtain ⟨R,r,_,_,_⟩ := raw_nor_kb_order word p
  obtain ⟨R',r',_,_,_⟩ := raw_nor_kb_order word p'
  obtain ⟨B,b⟩ := actual_old_order_cut (A := A) (R := R)
  obtain ⟨B',b'⟩ := actual_old_order_cut (A := A') (R := R')
  exact (loc M (self_inclusion M) q T M.omega M.empty M.empty j a M.empty a' M.empty X X' R R' A A' B B'
    jw p p' r r' ca ca' b b' eq (fun _ _ => Iff.rfl)).1


end IU13B1.NativeProjection
