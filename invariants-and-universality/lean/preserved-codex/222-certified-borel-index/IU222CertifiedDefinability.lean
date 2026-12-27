import IU222CertifiedRecognition
import J821FirstFit

open IU16410 IU823FO IU823FO.Machine IU821FO Classical
open IU225.FiniteCert IU225.PackedProgram

noncomputable section
namespace IU222FO.CertifiedRecoding

universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

set_option maxHeartbeats 14000000
set_option maxRecDepth 4500

private theorem backD {w n : Γ → N M} (hw : Num A w) (hn : Num A n) :
    Num A (fun a => back (w a) (n a)) :=
  Num.iter hw hn (Num.norm (V.last A.up)).lo

private theorem instructionD {c j : Γ → N M} (hc : Num A c) (hj : Num A j) :
    Num A (fun a => instruction (c a) (j a)) := by
  change Num A (fun a => hi (back (hi (hi (c a))) (cut (pred (lo (c a))) (j a))))
  exact (backD hc.hi.hi (hc.lo.pred.cut hj)).hi

private theorem finiteRuleD {o : Γ → Fn M} {r w k i y v : Γ → N M}
    (ho : FnV A o) (hr : Num A r) (hw : Num A w) (hk : Num A k)
    (hi : Num A i) (hy : Num A y) (hv : Num A v) :
    D A (fun a => Rule (o a) (r a) (w a) (k a) (i a) (y a) (v a)) := by
  obtain ⟨t,ht,rfl⟩ := ho.repr
  unfold Rule Ready value
  repeat' first
    | with_reducible apply cell_num | with_reducible apply known_d | fo7

private theorem finiteValidD {o : Γ → Fn M} {c w : Γ → N M}
    (ho : FnV A o) (hc : Num A c) (hw : Num A w) :
    D A (fun a => Valid (o a) (c a) (w a)) := by
  unfold Valid lengthOf
  apply D.allN
  let q := Num.norm (V.last A)
  exact (q.lt hw.up.lo).imp
    (((hw.up.look q).lo.eq (Num.const 0)).neg.imp
    ((q.lo.lt hc.up.lo).and
     (finiteRuleD ho.up (instructionD hc.up q.lo) hw.up q.lo q.hi
      (hw.up.look q).lo.pred (hw.up.look q).hi)))

/-- One formula even when the oracle and target vary in this very model.
This is the definability of finite checks, not total executions. -/
theorem checksD {r s : Γ → Real M} {c i w : Γ → N M}
    (hr : RV A r) (hs : RV A s) (hc : Num A c) (hi : Num A i) (hw : Num A w) :
    D A (fun a => Checks (bit (r a)) (c a) (i a) (bit (s a) (i a)) (w a)) :=
  (hc.hi.lo.lt hc.lo).and ((known_d hw hc.hi.lo hi (hs.bit.call hi)).and
    (finiteValidD hr.bit hc hw))

theorem recognizesD {r s : Γ → Real M} {c : Γ → N M}
    (hr : RV A r) (hs : RV A s) (hc : Num A c) :
    D A (fun a => Recognizes (r a) (s a) (c a)) := by
  unfold Recognizes
  apply D.allN; apply D.exN
  exact checksD hr.up.up hs.up.up hc.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up))

/-- The pair code carries the original finite output label and only counts
programs whose certificates actually recognize the represented real. -/
def Tagged (tag : N M) (r s : Real M) (c : N M) : Prop :=
  lo c = tag ∧ Recognizes r s (hi c)

theorem taggedD {tag c : Γ → N M} {r s : Γ → Real M}
    (ht : Num A tag) (hc : Num A c) (hr : RV A r) (hs : RV A s) :
    D A (fun a => Tagged (tag a) (r a) (s a) (c a)) :=
  (hc.lo.eq ht).and (recognizesD hr hs hc.hi)

theorem least_tagged (tag : N M) (r s : Real M) :
    TLe s r ↔ ∃ c, Smallest (Tagged tag r s) c := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (tLe_iff_certificates r s).mp h
    apply Machine.least (taggedD (Num.const tag) (Num.norm (V.root M)) (RV.const r) (RV.const s))
    exact ⟨cp tag c,by simpa only [Tagged,lo_cp,hi_cp,true_and] using hc⟩
  · rintro ⟨c,⟨_,hc⟩,_⟩
    exact (tLe_iff_certificates r s).mpr ⟨hi c,hc⟩

theorem tagged_output {tag tag' c : N M} {r s s' : Real M}
    (h : Tagged tag r s c) (h' : Tagged tag' r s' c) : tag = tag' ∧ s = s' :=
  ⟨h.1.symm.trans h'.1,recognizes_unique h.2 h'.2⟩

end IU222FO.CertifiedRecoding
