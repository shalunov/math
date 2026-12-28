import SpectrumSentence1773

/-! Single-filter transfer. Index bounds at each cut are internal, including those at the last cut. The graph and the four minima are read in one extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

theorem cut_transfer (Z : GroundZF M) (gen : Generic Q G) (safe : ¬ Forbidden Z Q G)
    (h : CutData M D L V a b i r) :
    Old Z Q G r ∧ CutData (extension Q G) D L V a b i r := by
  have W := ground_space Q Z
  have inc := ground_subset_extension Q (Z.basic.checkFragment Q) gen
  have pre := (preservation_iff Z gen).mpr safe
  obtain ⟨eq,rm,sing,_,⟨d,dr,cof,di,idd⟩,x,y,ix,xa,yb,q,qr,zero,dq,bq⟩ := h
  have dm := W.down rm dr
  have cf := pre.2 _ rm sing.1.1.1 _ dm cof
  have ir := (pre.1 _ rm).mp sing.1.1
  have t := index_transfer W inc pre rm ix
  have nf : ¬ Fixed (extension Q G) r := by
    rintro ⟨f,fm,inj,full,_⟩
    obtain ⟨g,gm,map,reads,_⟩ := t.2.2.2.2.2
    apply ir.2 _ ix.2.1
    apply reduce_size (generic_space Z gen) (inc rm) (inc (W.down rm ix.1))
      (inc (W.down rm ix.2.1)) _ t.2.2.2.2.1
    apply index_comparison (generic_space Z gen) (inc rm) (inc (W.down rm ix.1)) fm gm inj map
    intro j hj s e
    have sr := (pair_mem_prod.mp (inj.1.1 e)).2
    exact (reads _ sr).mp ((full s sr).mpr ⟨j,hj,e⟩)
  exact ⟨old Z gen rm,eq,inc rm,⟨⟨ir,sing.1.2⟩,d,dr,cf⟩,nf,⟨d,dr,cf,di,idd⟩,
    x,y,t,xa,yb,q,qr,zero,dq,bq⟩

/-- Literal data in the one extension at the indicated selection. -/
def AtSelection (Z : GroundZF M) (D L V a b T E R : ZFSet.{u}) (s : Input M D)
    (Q : InternalForcing M) (G : Set Q.Conditions) :=
  let N := extension Q G
  let c := siteSpectrum N D L V
  let j := selected D L T s.val
  Preserves M N ∧ Scale N D L V ∧ Table N D L V s.val T E j ∧
  Parameters Z Q G D L a b V s.val T E j ∧ Reads Q Z G ∧
  Values N L V j (atSites D s.val) ∧
  (∀ p ∈ through D, Limit p → Old Z Q G (cut L V p) ∧ CutData N D L V a b p (cut L V p)) ∧
  c ∈ M ∧ ClosedCode M D c ∧ Computes D s.val c ∧
  (∀ x, pair s.val x ∈ R ↔ c = x) ∧
  (∀ x, NamedSpectrum Z Q G D L V x ↔ c = x)

theorem at_selection (Z : GroundZF M) (h : Hyp M D L)
    (t : GroundData M D L V a b T E J X Y I A R H U K)
    (s : Input M D) (gen : Generic Q G) (safe : ¬ Forbidden Z Q G)
    (disp : Display (extension Q G) D V (selected D L T s.val)) :
    AtSelection Z D L V a b T E R s Q G := by
  obtain ⟨δ,rfl⟩ := (show ∃ δ, D = ord δ from ⟨_,(rank_code h.cf.1).symm⟩)
  have d := t.data
  have idx := t.index.bound d.space d.bound t.first
  obtain ⟨pr,sc,tab,reads,vals,eq⟩ :=
    consume Z gen h d.values d.scale idx (data_table d s) safe disp
  rw [exact_sites] at tab
  let c := siteSpectrum (extension Q G) (ord δ) L V
  have ce : c = closedSet (accumulation (decode s)) :=
    (spectrum_code _ _ _ δ).trans (congrArg closedSet eq)
  have code := (raw_ground h d c).mp ⟨s,ce.symm⟩
  have comp := (computes s code.2.1).mpr ce.symm
  have graph (x) : pair s.val x ∈ R ↔ c = x :=
    (t.ground.maps.read s x).trans (by rw [ce])
  refine ⟨pr,sc,tab,names_read Z gen d t.index s,reads,?_,
    fun p hp lim => cut_transfer Z gen safe (t.bounds p hp lim),
    code.1,code.2,comp,graph,?_⟩
  · unfold atSites
    rw [show (ord δ).rank = δ from ord_unique (rank_code (ordinal_code _))]
    exact vals
  intro x
  exact (named_iff Z gen d.dom d.bound d.values).trans
    ⟨fun m => m.2,fun e => ⟨e ▸ code.1,e⟩⟩

theorem AtSelection.on_point {Z : GroundZF M} {s : Input M D}
    (v : AtSelection Z D L V a b T E R s Q G) (p) (hp : p ∈ through D) :
    (Limit p ∧ MoreThanOne (extension Q G) .valency (cut L V p)) ↔ Approaches s.val p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,comp,_⟩ := v
  exact (and_iff_right hp).symm.trans (ZFSet.mem_sep.symm.trans (comp _ hp))

end ClosedSites.Model.Preparation
end
