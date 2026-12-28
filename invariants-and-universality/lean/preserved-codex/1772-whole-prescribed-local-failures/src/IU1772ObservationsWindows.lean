import IU1772ObservationsKeys
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def edgeCuts (t : ZFSet.{u}) := pairSep (fun k p => Field p fun x y => x ∈ k ∧ y ∈ k) t (prod t t)
def markCuts (t e b J : ZFSet.{u}) := pairSep (fun k p => Field p fun j a => j ∈ b ∧
    (∃ l ∈ k, pair j l ∈ J) ∧ Field a fun x y => (x = t ∨ x ∈ k) ∧ y ∈ k) t (entries e t)

theorem edges_mem (W : Space M) (tm : t ∈ M) : edgeCuts t ∈ M := by
  have tr : Transitive M := fun _ h _ v => W.down h v
  exact relation W tm (W.prod tm tm) (two tm tm) _
    (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × _) x y => x ∈ w.2.1 ∧ y ∈ w.2.1)
      ((Test.mem Slot.new.up Slot.new.up.up.up).and (Test.mem Slot.new Slot.new.up.up.up)))

theorem marks_mem (W : Space M) (tm : t ∈ M) (em : e ∈ M) (bm : b ∈ M) (jm : J ∈ M) :
    markCuts t e b J ∈ M := by
  have tr : Transitive M := fun _ h _ v => W.down h v
  have v := (two bm jm).cons tm
  exact relation W tm (W.prod em (letters_mem W tm)) v _
    (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × _) j a => j ∈ b ∧
      (∃ l ∈ w.2.1, pair j l ∈ J) ∧ Field a fun x y => (x = t ∨ x ∈ w.2.1) ∧ y ∈ w.2.1)
      ((Test.mem Slot.new.up (parameter v 1).up.up.up.up).and
        ((Test.someIn W Slot.new.up.up.up
          (Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up.up.up)).and
          (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × _) x y =>
            (x = t ∨ x ∈ w.2.2.2.1) ∧ y ∈ w.2.2.2.1)
            (((Test.eq Slot.new.up (parameter v 0).up.up.up.up.up.up).or
              (Test.mem Slot.new.up Slot.new.up.up.up.up.up)).and
              (Test.mem Slot.new Slot.new.up.up.up.up.up))))))

theorem edges_size (W : Space M) (a : Arithmetic M n t) (kt : k ∈ t) :
    Fits M n (payload (prod t t) (edgeCuts t) k) := by
  have m := payload_mem' W (W.prod a.tm a.tm) (edges_mem W a.tm) (W.down a.tm kt)
  have b : Fits M n k := ⟨W.down a.tm kt,a.bound _ kt⟩
  refine (b.prod W a.idx.1 a.sq b).sub W a.idx.1 m ?_
  intro x l
  obtain ⟨_,_,y,z,rfl,u⟩ := (rel_pair.mp (payload_iff.mp l).2)
  exact pair_mem_prod.mpr u

theorem marks_size (W : Space M) (a : Arithmetic M n t) (em : e ∈ M)
    (bm : b ∈ M) (jm : J ∈ M) (inj : Injects b t J) (kt : k ∈ t) :
    Fits M n (payload (entries e t) (markCuts t e b J) k) := by
  have m := payload_mem' W (W.prod em (letters_mem W a.tm)) (marks_mem W a.tm em bm jm) (W.down a.tm kt)
  have v := span_size W a bm jm inj kt
  have r := (tagged_size W a kt).prod W a.idx.1 a.sq ⟨W.down a.tm kt,a.bound _ kt⟩
  refine (v.prod W a.idx.1 a.sq r).sub W a.idx.1 m ?_
  intro x l
  obtain ⟨_,_,j,c,rfl,q,w,u,z,rfl,y,h⟩ := rel_pair.mp (payload_iff.mp l).2
  exact pair_mem_prod.mpr ⟨mem_sep.mpr ⟨q,w⟩,pair_mem_prod.mpr ⟨mem_insert_iff.mpr y,h⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
