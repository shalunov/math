import IU891Weaving
import IU881Fubini

/-! Fubini for selected tapes, and the actual single degree laws. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem fill_fair (ad : AD M) {D₀ : N M → Prop} {σ : Fn M}
    (d : RowSet D₀) (g : Inside σ) (h : OnRows D₀ σ) {P : Real M → Prop} (e : OneEvent P) :
    Fair M (fun x => Fair M (fun y => P (fill D₀ σ x y))) ↔ Fair M P :=
  (fubini ad (p:=fun x y => P (fill D₀ σ x y)) (fun a b => e (fillV d g a b))).symm.trans
    (fill_joint d g h P)

theorem split_fair (ad : AD M) (ne : i ≠ j) {P : Real M → Real M → Prop} (d : binaryD P) :
    Fair M (fun z => P (row M z i) (row M z j)) ↔ Fair M (fun x => Fair M (P x)) :=
  (two_joint ne P).trans (fubini ad d)

theorem split_reverse (ad : AD M) (ne : i ≠ j) {P : Real M → Real M → Prop} (d : binaryD P) :
    Fair M (fun z => P (row M z i) (row M z j)) ↔ Fair M (fun y => Fair M (fun x => P x y)) :=
  (split_fair ad ne d).trans (interchange ad d)

theorem site_nat (h : T.site j t) : M.mem t M.omega := by
  have e := h.2.2
  rcases (T.random j h.1 h.2.1).parameters.1 with g|g
  · change T.rows j = _ at g
    rwa [g] at e
  · exact Slots.nat_sub ⟨_,g⟩ t e

theorem row_index {s t : M.obj} (hs : M.mem s M.omega) (ht : M.mem t M.omega)
    (e : asN M s = asN M t) : s = t := by
  have g := congrArg N.v e
  change (asN M (⟨s,hs⟩ : N M).v).v = (asN M (⟨t,ht⟩ : N M).v).v at g
  rw [asN_v,asN_v] at g
  exact g

theorem row_translated (h : T.site j t) :
    Translated M (T.par j t) (rowLaw T.w j t) := by
  have z := T.random j h.1 h.2.1
  refine ⟨row_ultra T.valid h.1 z h.2.2,fun B b => ?_⟩
  exact (represented_row T.valid h.1 z h.2.2 b).trans
    (row_fair (asN M t) (fun x => M.mem (degree (join (T.par j t) x)) B))

theorem translated_event {b : Real M} {L : M.obj} (a : Translated M b L)
    {P : M.obj → Prop} (d : D (base M) P) :
    Big M L P ↔ Fair M (fun z => P (degree (join b z))) := by
  obtain ⟨X,m⟩ := sep (degrees M) d
  have h : M.sub X (degrees M) := fun _ y => ((m _).mp y).1
  rw [big_congr (q:=fun q => M.mem q X) a.proper (fun _ hx =>
      ((m _).trans (and_iff_right hx)).symm),a.proper.big_iff h,a.law X h]
  exact fair_congr fun _ => (m _).trans (and_iff_right (in_degrees _))

theorem translated_pair {b c : Real M} {L K : M.obj} (u : Translated M b L)
    (v : Translated M c K) {P : M.obj → M.obj → Prop}
    (d : ∀ {Δ : Type u} {G : Ctx M Δ} {x y : Δ → M.obj}, V G x → V G y →
      D G (fun z => P (x z) (y z))) :
    Big M L (fun x => Big M K (P x)) ↔
      Fair M (fun z => Fair M (fun w => P (degree (join b z)) (degree (join c w)))) := by
  rw [translated_event u (IU882.dBig _ (d (V.root M).up (V.last _)))]
  exact fair_congr fun _ => translated_event v (d (V.const _) (V.root M))

theorem joint_degrees (ad : AD M) (h : T.site j s) (g : T.site j t) (ne : s ≠ t)
    (B : M.obj) :
    Big M T.full (fun q => M.mem (M.ordered (read M (position T.w T.n j s) q)
      (read M (position T.w T.n j t) q)) B) ↔
    Big M (rowLaw T.w j s) (fun d => Big M (rowLaw T.w j t) (fun e => M.mem (M.ordered d e) B)) := by
  have l : asN M s ≠ asN M t := fun e => ne (row_index (site_nat h) (site_nat g) e)
  apply Iff.trans (common_tape T.valid h.1 (T.random j h.1 h.2.1) h.2.2 g.2.2 B)
  apply Iff.trans _ (translated_pair (row_translated h) (row_translated g)
    (P:=fun d e => M.mem (M.ordered d e) B) (fun x y => (x.ord y).mem (V.const B))).symm
  exact split_fair ad l (P:=fun x y => M.mem (M.ordered (degree (join (T.par j s) x))
    (degree (join (T.par j t) y))) B) fun x y =>
      ((V.degree (joinV (RV.const _) x)).ord (V.degree (joinV (RV.const _) y))).mem (V.const B)

end IU891.Ordered
