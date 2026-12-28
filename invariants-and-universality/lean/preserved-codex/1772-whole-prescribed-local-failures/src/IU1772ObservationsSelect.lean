import IU1772ObservationsMutual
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
variable {v₁ v₂ v₃ : El t → ZFSet.{u}}
variable (W : Space M) (V' : Space N) (inc : M ⊆ N) (hyp₁ : Hyp M D L)
    (cap₁ : Capacity M n t e) (ar : Arithmetic N n t) (dn : D ∈ n) (id : i ∈ D)
    (vs : ∀ j, v₁ j ∈ Short M n t) (bs : ∀ j, v₂ j ∈ Short M n (prod t t))
    (fs : ∀ j, v₃ j ∈ Short M n (entries e t)) (nf : ∀ j, Narrow t (v₃ j))
    (ev : Encoded N v₁) (eb : Encoded N v₂) (ef : Encoded N v₃)

include W V' inc hyp₁ cap₁ ar dn id vs bs fs nf ev eb ef in
theorem matching (bm : b ∈ M) (jm : J ∈ M) (inj : Injects b t J)
    (dk : Encoded N (fun j => domainOf e (letters t) (v₃ j))) (kb : ∀ j, domainOf e (letters t) (v₃ j) ⊆ b)
    (ks : ∀ j, domainOf e (letters t) (v₃ j) ∈ M ∧ SmallIn M n (domainOf e (letters t) (v₃ j))) :
    ∃ i j : El t, i.val ∈ j.val ∧ Mutual (v₁ i) (v₂ i) (v₃ i) (v₁ j) (v₂ j) (v₃ j) := by
  have tm := cap₁.lower.tm
  have em := cap₁.upper.tm
  have vs' (j) := (short_iff.mp (vs j)).1
  have fs' (j) := (short_iff.mp (fs j)).1
  have ds (j) : domainOf e (letters t) (v₃ j) ⊆ e := fun _ m => (mem_sep.mp m).1
  obtain ⟨R,rm,p⟩ := footprint_matrix V' ar.tm (inc em) (inc jm) ev dk vs' ds
  have sz (j) : Outline t e J (v₁ j) (v₃ j) ∈ M ∧
      SmallIn M n (Outline t e J (v₁ j) (v₃ j)) := by
    obtain ⟨m,s⟩ := ks j
    have idx := Indexed.sub W (cap₁.index W) m (ds j)
    have l := labels_small W cap₁.lower.idx.1 tm jm inj idx (kb j) s
    have u := collect_mem W tm m jm
    obtain ⟨_,v,r⟩ := short_iff.mp (vs j)
    exact ⟨W.union v u,small_union W cap₁.lower.idx.1 cap₁.lower.reg v u r l⟩
  have su (j) : Outline t e J (v₁ j) (v₃ j) ⊆ t :=
    fun _ m => (mem_union.mp m).elim (fun k => vs' j k) (fun k => (collect_iff.mp k).1)
  obtain ⟨bd,cut⟩ := reflect_keys V' ar p su (fun j => inc (sz j).1)
    (fun j => transfer_small inc (sz j).2)
  have m := inc (W.prod tm tm)
  have l := inc (W.prod em (letters_mem W tm))
  obtain ⟨X,xm,x⟩ := Encoded.rows V' ar.tm m eb (fun j => (short_iff.mp (bs j)).1)
  obtain ⟨Y,ym,y⟩ := Encoded.rows V' ar.tm l ef fs'
  have u : Matrix (prod t t) X v₂ := x
  have w : Matrix (entries e t) Y v₃ := y
  have r := agree_compare W V' inc hyp₁ dn id cap₁.lower ar.tm m (inc (edges_mem W tm))
    (fun _ k => edges_size W cap₁.lower k) xm u bs
  have s := agree_compare W V' inc hyp₁ dn id cap₁.lower ar.tm l (inc (marks_mem W tm em bm jm))
    (fun _ k => marks_size W cap₁.lower em bm jm inj k) ym w fs
  apply select_pair V' ar
  refine ⟨_,R,r.combine V' ar.tm ar.idx.1 ar.sq s,rm,bd,?_⟩
  intro j _ ne cf cl
  obtain ⟨a,m,q⟩ := cut j ne cf cl
  refine ⟨a,m,?_⟩
  intro k kj ak i ij eq
  have kt := ar.rt.1.1.1 _ j.property _ kj
  obtain ⟨eq₁,eq₂⟩ := mem_inter.mp eq
  exact agreement ar.rt.1.1 kt (vs' i) (fs' i) (fs' j) (nf i) (nf j) (kb i) inj
    (q k kj ak i ij) ((agree_iff V' ar.tm u kt j i).mp eq₁).symm
    ((agree_iff V' ar.tm w kt j i).mp eq₂).symm

include W V' inc hyp₁ cap₁ ar dn id vs bs fs nf ev eb ef in
theorem reflected_match (te : Next M t e) (re : Regular N e) :
    ∃ i j : El t, i.val ∈ j.val ∧ Mutual (v₁ i) (v₂ i) (v₃ i) (v₁ j) (v₂ j) (v₃ j) := by
  have em := cap₁.upper.tm
  have u := letters_size W hyp₁ cap₁ (cap₁.lower.rt.1.1.1 _ cap₁.lower.nt _ dn) id te
  have ix := indexed_below W cap₁.upper.idx u.1 u.2
  have r (j) := keys_small W hyp₁ cap₁ ix (fs j)
  have d := active_codes V' ar.tm (inc em) (inc u.1) ef (fun j => (short_iff.mp (fs j)).1)
    (fun j => inc (r j).1)
  have ie := high_index V' (inc em) re te.1 cap₁.lower.nt
  have s (j) : domainOf e (letters t) (v₃ j) ⊆ e := fun _ k => (mem_sep.mp k).1
  have m (j) : SmallIn N e (domainOf e (letters t) (v₃ j)) := by
    obtain ⟨k,kn,q⟩ := transfer_small inc (r j).2
    exact ⟨k,re.1.1.1 _ te.1 _ (ar.rt.1.1.1 _ ar.nt _ kn),q⟩
  obtain ⟨b,be,sb⟩ := envelope V' ar.tm ie re te.1 d s m
  obtain ⟨J,jm,l⟩ := cap₁.upper.bound _ be
  exact matching W V' inc hyp₁ cap₁ ar dn id vs bs fs nf ev eb ef (W.down em be) jm l d sb r
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
