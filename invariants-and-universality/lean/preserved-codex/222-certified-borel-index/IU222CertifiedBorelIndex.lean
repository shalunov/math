import IU222CertifiedBorelBank
import IU823Interpret

open IU16410 IU823FO IU823FO.Machine IU821FO

noncomputable section
namespace IU222FO.CertifiedRecoding

universe u
variable {M : Model.{u}}
set_option maxHeartbeats 12000000
set_option maxRecDepth 4800

private def GoodWord (tag q w : N M) : Prop :=
  ∀ x y : Real M, InCyl (join x y) w →
    Stage tag (lo q) (lo (hi q)) (hi (hi q)) x y

private theorem goodWordD (tag : N M) :
    D (base M) (fun z => GoodWord tag (lo (asN M z)) (hi (asN M z))) := by
  unfold GoodWord
  apply IU821FO.allR; apply IU821FO.allR
  let x := (RV.view (V.last (base M))).up
  let y := RV.view (V.last (base M).up)
  let z := (Num.norm (V.root M)).up.up
  exact (inCylD (x.join y) z.hi).imp
    (stageD (Num.const tag) z.lo.lo z.lo.hi.lo z.lo.hi.hi x y)

/-- A real in the model uniformly codes all open stages of the exact
least genuine oracle index for this discrete tag. The input carrier is
the original even/odd interleaving. -/
theorem open_index_bank (tag : N M) :
    ∃ C : Real M, ∀ r s i b k,
      OpenAt C (cp i (cp b k)) (join r s) ↔ Stage tag i b k r s := by
  obtain ⟨C,mk⟩ := mark_set (GoodWord tag) (goodWordD tag)
  refine ⟨C,fun r s i b k => ?_⟩
  constructor
  · rintro ⟨w,h,p⟩
    simpa only [lo_cp,hi_cp] using ((mk _ _).mp h) r s p
  · intro stage
    obtain ⟨w,hr,hs⟩ := stage_open stage
    exact ⟨w,(mk _ _).mpr (by simpa only [GoodWord,lo_cp,hi_cp] using hs),hr⟩

/-- Internally coded Borel graph of the least tagged recognizing index.
It returns the singleton of that index when the second real is computed
from the first, and all zero bits otherwise; it makes no totality query
about the original program. -/
theorem borel_tagged_index (tag : N M) :
    ∃ C : Real M, ∃ G : M.obj, Borel G C ∧
      ∀ r s a, Rel G (join r s) a ↔
        ∀ i, bit a i = 1 ↔ Smallest (Tagged tag r s) i := by
  obtain ⟨C,p⟩ := open_index_bank tag
  obtain ⟨G,h⟩ := graph_of_code C
  refine ⟨C,G,h,fun r s a => (read_rel h.1).trans ?_⟩
  unfold Reads
  exact forall_congr' fun i =>
    iff_congr Iff.rfl ((exists_congr fun b => forall_congr' (p r s i b)).trans all_stages_iff)

/-- Given the first representative, two recognized observations with the
same actual numerical index have the same finite label and second real. -/
theorem recover_tagged_observation {tag tag' i : N M} {r s s' : Real M}
    (a : Smallest (Tagged tag r s) i) (b : Smallest (Tagged tag' r s') i) :
    tag = tag' ∧ s = s' :=
  tagged_output a.1 b.1

private def DecoderWord (i w : N M) : Prop :=
  ∀ r a : Real M, InCyl (join r a) w → DecodesOne r a i

private theorem decoderWordD :
    D (base M) (fun z => DecoderWord (lo (lo (asN M z))) (hi (asN M z))) := by
  unfold DecoderWord
  apply IU821FO.allR; apply IU821FO.allR
  let x := (RV.view (V.last (base M))).up
  let y := RV.view (V.last (base M).up)
  let z := (Num.norm (V.root M)).up.up
  exact (inCylD (x.join y) z.hi).imp (decodesOneD x y z.lo.lo)

theorem borel_decoder (M : Model.{u}) :
    ∃ C : Real M, ∃ G : M.obj, Borel G C ∧
      ∀ r a b, Rel G (join r a) b ↔
        ∀ i, bit b i = 1 ↔ DecodesOne r a i := by
  obtain ⟨C,mk⟩ := mark_set (fun j w => DecoderWord (lo j) w) (decoderWordD (M := M))
  have open_eq (r a : Real M) (i j k : N M) :
      OpenAt C (cp i (cp j k)) (join r a) ↔ DecodesOne r a i := by
    constructor
    · rintro ⟨w,h,p⟩
      simpa only [lo_cp] using ((mk _ _).mp h) r a p
    · intro hd
      obtain ⟨w,h,hs⟩ := decodes_open hd
      exact ⟨w,(mk _ _).mpr (by simpa only [DecoderWord,lo_cp] using hs),h⟩
  obtain ⟨G,h⟩ := graph_of_code C
  refine ⟨C,G,h,fun r a b => (read_rel h.1).trans ?_⟩
  unfold Reads
  exact forall_congr' fun i => iff_congr Iff.rfl ⟨
    fun ⟨j,hj⟩ => (open_eq r a i j 0).mp (hj 0),
    fun hs => ⟨0,fun k => (open_eq r a i 0 k).mpr hs⟩⟩

/-- On the actual reducibility arm the two same-model Borel objects
are a faithful coding and decoding, so the recoded observation with
its source recovers both the old target and the finite label. -/
theorem borel_recode_and_recover (tag : N M) :
    ∃ C D : Real M, ∃ G H : M.obj, Borel G C ∧ Borel H D ∧
      (∀ r s a, Rel G (join r s) a ↔
        ∀ i, bit a i = 1 ↔ Smallest (Tagged tag r s) i) ∧
      (∀ r s a, Rel G (join r s) a → TLe s r →
        Rel H (join r a) s ∧ ∃ i, bit a i = 1 ∧ lo i = tag) := by
  obtain ⟨C,G,hC,hG⟩ := borel_tagged_index tag
  obtain ⟨D,H,hD,hH⟩ := borel_decoder M
  refine ⟨C,D,G,H,hC,hD,hG,fun r s a hg ht => ?_⟩
  obtain ⟨c,hc⟩ := (least_tagged tag r s).mp ht
  have ha (i : N M) : bit a i = 1 ↔ i = c :=
    ((hG _ _ _).mp hg i).trans ⟨fun h => h.eq hc,fun e => e ▸ hc⟩
  exact ⟨(hH _ _ _).mpr (fun i => (recognizes_readback hc.1.2 ha i).symm),
    ⟨c,(ha _).mpr rfl,hc.1.1⟩⟩

end IU222FO.CertifiedRecoding
