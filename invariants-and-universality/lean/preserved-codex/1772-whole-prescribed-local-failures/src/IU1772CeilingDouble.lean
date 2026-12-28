import IU1772CeilingTags
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem tagged_injection (W : Space M) (nm : n ∈ M) (zn : (∅ : ZFSet.{u}) ∈ n)
    (p : Pow M n X) (q : Pow M (dropZero n) Y)
    (r : Pow M X A) (s : Pow M Y B₀) (idx : Indexed M A) :
    Below M (prod B₀ B₀) A := by
  let R := pairSep (fun i c => split M i fun a b => Sides ∅ X a b c) (prod B₀ B₀) A
  have zm := W.down nm zn
  have v := two p.1 zm
  have rm : R ∈ M := relation W (W.prod s.1 s.1) r.1 v _
    (splitTest W Slot.new.up (fun w a b => Sides ∅ X a b w.1)
      (Test.every W (parameter v 0).up.up.up.up ((Test.mem Slot.new Slot.new.up.up.up).iff
        (sideTest W (parameter v 1).up.up.up.up.up Slot.new.up.up Slot.new.up Slot.new))))
  refine thin_relation W (W.prod s.1 s.1) idx rm ?_ ?_
  · intro i ib
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp ib
    have am := W.down s.1 ha
    have bm := W.down s.1 hb
    have k := (two am bm).cons zm
    let c := ZFSet.sep (InSide ∅ a b) X
    have cm : c ∈ M := sep_mem W p.1 k _
      (sideTest W (parameter k 0) (parameter k 1) (parameter k 2) input)
    have ca : c ∈ A := (r.2 _).mpr ⟨cm,fun _ m => (mem_sep.mp m).1⟩
    exact ⟨c,ca,rel_pair.mpr ⟨pair_mem_prod.mpr ⟨ha,hb⟩,ca,split_iff.mpr
      ⟨am,bm,fun _ h => ⟨fun l => (mem_sep.mp l).2,fun l => mem_sep.mpr ⟨h,l⟩⟩⟩⟩⟩
  intro i j c l k
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (rel_pair.mp l).1
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (rel_pair.mp k).1
  have h {w : ZFSet.{u}} := sides_read (w := w) W p q zn nm ((s.2 _).mp ha).2 ((s.2 _).mp hb).2
    (split_iff.mp (rel_pair.mp l).2.2).2.2
  have g {w : ZFSet.{u}} := sides_read (w := w) W p q zn nm ((s.2 _).mp hx).2 ((s.2 _).mp hy).2
    (split_iff.mp (rel_pair.mp k).2.2).2.2
  have ex {a x : ZFSet.{u}} (aB : a ∈ B₀) (xB : x ∈ B₀)
      (eq : ∀ w ∈ Y, w ∈ a ↔ w ∈ x) : a = x := ZFSet.ext fun _ =>
    ⟨fun t => (eq _ (((s.2 _).mp aB).2 t)).mp t,fun t => (eq _ (((s.2 _).mp xB).2 t)).mpr t⟩
  exact congrArg₂ pair (ex ha hx (fun _ u => (h u).1.symm.trans (g u).1))
    (ex hb hy (fun _ u => (h u).2.symm.trans (g u).2))

theorem double_square (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (nm : Indexed M n) (sub : O ⊆ n) (p : Pow M n X) (r : Pow M X A) :
    Below M (prod A A) A := by
  obtain ⟨dm,w⟩ := room W om o nm.1 sub
  obtain ⟨Y,q⟩ := W.power dm
  obtain ⟨B₀,s⟩ := W.power q.1
  have v := power_inj W p.1 q.1 r s (power_inj W nm.1 dm p q w)
  have idx := Indexed.power W H (Indexed.power W H nm p) r
  exact compose_injections W (W.prod r.1 r.1) (W.prod s.1 s.1) r.1
    (times W r.1 s.1 r.1 s.1 v v) (tagged_injection W nm.1 (sub (o.mem 0)) p q r s idx)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
