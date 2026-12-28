import IU13BNativeRawSupportAgreement
import IU13BNativePartialTapeExtend
import IU13BNativeFrozenFourthBody

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} {F d π i q T Y R S A I z B D L K x : M.obj}
variable {m n u v b₀ c₀ : M.obj}

theorem frozen_support_constrained_iff (grid : Grid M π) (pair : Pairing M q)
    (iw : M.mem i M.omega)
    (book : Codebook M A I z B D) (root : M.mem x A) (sign : Bool)
    (byr : Baire M Y)
    (raw : M.Rel (M.power M.omega) Y R (FrozenTest M A I z B D L K x sign))
    (fw : M.Rel (M.power M.omega) Y S (Combined M M.omega M.empty M.one q π i R))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s sign))
    (mw : M.mem m M.omega) (nw : M.mem n M.omega) (c₀m : M.Map c₀ n M.omega)
    (part : PartialTape M q n c₀ v b₀) :
    SectionSupport M Y S m u c₀ ↔ RawConstrainedSupport M π i T m n u v b₀ := by
  constructor
  · rintro ⟨a,c,ar,ua,cy,csub,sc⟩
    obtain ⟨w,b,r,t,put,rr⟩ := (fw.2 _ _ ((M.laws.power_spec _ _).mpr ar) cy).mp sc
    have tape := tape_graph_iff.mp t
    have rb : real M r := (M.laws.power_spec _ _).mpr (fun j h => ((put j).mp h).1)
    obtain ⟨wv,bs⟩ := partial_tape_of_full pair nw ((byr _).mp cy) c₀m csub part tape
    have read := (raw.2 _ _ rb ((byr _).mpr tape.2.1)).mp rr
    refine ⟨r,b,rb,tape.2.1,?_,bs,(support_table_branch book root sign rb tape.2.1 table).mp read⟩
    exact (overwrite_support_iff grid iw mw nw rb).mpr
      ⟨a,w,(M.laws.power_spec _ _).mpr ar,tape.1,ua,fun j hj => (wv _ hj).symm,put⟩
  · rintro ⟨r,b,rr,bm,guard,bs,trace⟩
    obtain ⟨a,w,ar,wr,ua,vw,put⟩ := (overwrite_support_iff grid iw mw nw rr).mp guard
    obtain ⟨c,cm,cs,tape⟩ := partialTape_extend pair nw c₀m part wr bm
      (fun j hj => (vw _ hj).symm) bs
    have read := (support_table_branch book root sign rr bm table).mpr trace
    have hit := (raw.2 _ _ rr ((byr _).mpr bm)).mpr read
    exact ⟨a,c,(M.laws.power_spec _ _).mp ar,ua,(byr _).mpr cm,cs,
      (fw.2 _ _ ar ((byr _).mpr cm)).mpr ⟨w,b,r,tape_graph_iff.mpr tape,put,hit⟩⟩

/-- Absolute finite analytic support of one genuine frozen fourth-track
closed body, through arbitrary authorized in-model transitive inclusion.
Both full Baire/Cantor inputs range over their own, possibly enlarged
model. Only the support query's internally finite prefixes are old. -/
theorem frozen_fourth_support_agreement (e : Inclusion M E)
    {Y' R' S' : E.obj} (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (pair : Pairing M q) (iw : M.mem i M.omega)
    (book : Codebook M A I z B D) (root : M.mem x A) (sign : Bool)
    (byr : Baire M Y) (byr' : Baire E Y')
    (raw : M.Rel (M.power M.omega) Y R (FrozenTest M A I z B D L K x sign))
    (raw' : E.Rel (E.power E.omega) Y' R'
      (FrozenTest E (e.j A) (e.j I) (e.j z) (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) sign))
    (fw : M.Rel (M.power M.omega) Y S (Combined M M.omega M.empty M.one q π i R))
    (fw' : E.Rel (E.power E.omega) Y' S'
      (Combined E E.omega E.empty E.one (e.j q) (e.j π) (e.j i) R')) :
    SupportAgreement e Y S Y' S' := by
  obtain ⟨U,T,_,_,table⟩ := local_support_table (A := A) (L := L) (K := K)
    (I := I) (z := z) (B := B) (D := D) (x := x) w sign
  have tableE (n u s : E.obj) (nw : E.mem n E.omega) (un : E.sub u n) (sm : E.Map s n E.omega) :
      E.atPair (e.j T) (E.ordered n u) s ↔
        NORPrefix E E.omega (e.j A) (e.j L) (e.j K) (e.j I) (e.j z) (e.j B) (e.j D)
          n u s ∧ SignedPrefix E (e.j I) (e.j z) (e.j x) s sign := by
    obtain ⟨n,nw₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ nw)
    obtain ⟨u,un₀,_,rfl⟩ := inclusion_finite_old e un (finite_of_le (sub_bound un) nw)
    obtain ⟨s,sm₀,rfl⟩ := inclusion_finite_map_old e nw₀ (e.natural.symm ▸ sm)
    exact old_support_table_read e book sign table nw₀ un₀ sm₀
  intro m u s mw sm
  obtain ⟨v,b₀,p⟩ := partial_tape_decode pair sm
  have p' := partial_tape_image e pair sm p
  have L₂ := frozen_support_constrained_iff (u := e.j u) (grid_up grid e) (pairing_image e pair)
    (e.natural ▸ (e.mem _ _).mpr iw) (codebook_image e book) ((e.mem _ _).mpr root)
    sign byr' raw' fw' tableE (e.natural ▸ (e.mem _ _).mpr mw) (e.natural ▸ (e.mem _ _).mpr mw)
    (e.natural ▸ map_image e sm) p'
  have L₁ := frozen_support_constrained_iff (u := u) grid pair iw book root sign byr raw fw table mw mw sm p
  exact L₂.trans ((raw_constrained_support_check e w dm di grid pair p.2.1 mw mw).trans L₁.symm)

end IU13B1.NativeProjection
