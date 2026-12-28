import IU13BNativeCantorBaireTape
import IU13BNativeGridPutRow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.Skipped IU13B2.Dyadic.StemCode

variable {M : ZFCModel.{0}}

def TapeGraph (M : ZFCModel.{0}) (N e o q c w b : M.obj) :=
  M.sub w N ∧ M.Map b N N ∧
  (∀ n, M.mem n N → (M.mem n w ↔ ∃ k, PairAt M q c n o k)) ∧
  ∀ n, M.mem n N → ∀ k, M.atPair b n k →
    (∃ a, PairAt M q c n a k) ∨ (¬∃ a v, PairAt M q c n a v) ∧ k = e

theorem tape_graph_iff {q c w b : M.obj} :
    TapeGraph M M.omega M.empty M.one q c w b ↔ Tape M q c w b := by
  constructor
  · rintro ⟨ww,bm,read,all⟩
    exact ⟨(M.laws.power_spec _ _).mpr ww,bm,read,fun _ n => all _ n _ (bm.2 _ n).2⟩
  · rintro ⟨ww,bm,read,all⟩
    exact ⟨(M.laws.power_spec _ _).mp ww,bm,read,fun _ n _ e => (map_at bm e) ▸ all _ n⟩

def Combined (M : ZFCModel.{0}) (N e o q π i T a c : M.obj) :=
  ∃ w b r, TapeGraph M N e o q c w b ∧ PutRow M N π i a w r ∧ M.atPair T r b

variable {π i Y T : M.obj}

/-- Absorb one Cantor witness into the existing Baire tape, retaining
only the original packed first tracks as the base. Every tape is
internally decoded, and truncation of the fixed original overwrite
depends on true internally finite prefix bounds. -/
theorem absorb_real_track_closed (grid : Grid M π) (i : M.obj)
    (byr : Baire M Y) (closed : Rank.Height.closed M Y T) :
    ∃ S, Rank.Height.closed M Y S ∧
      ∀ a, real M a → ((∃ c, M.mem c Y ∧ M.atPair S a c) ↔
        ∃ w b r, real M w ∧ M.mem b Y ∧ PutRow M M.omega π i a w r ∧ M.atPair T r b) := by
  obtain ⟨q,pair⟩ := pairing_exists M
  obtain ⟨S,s⟩ := M.relate (M.power M.omega) Y
    (push M.omega (push M.empty (push M.one (push q (push π (push i (M.env T)))))))
    (fun v => Combined M (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 0) (v 1))
    (by unfold Combined TapeGraph PutRow PairAt Address; sets16410)
  change M.Rel (M.power M.omega) Y S
    (Combined M M.omega M.empty M.one q π i T) at s
  refine ⟨S,?_ ,?_⟩
  · intro a c ar cY miss
    have cm := (byr _).mp cY
    obtain ⟨w,b,dec⟩ := tape_decode pair cm
    obtain ⟨r,rr,put⟩ := put_row_exists M π i a w
    have bY := (byr _).mpr dec.2.1
    have bad : ¬M.atPair T r b := fun hit =>
      miss ((s.2 _ _ ar cY).mpr ⟨w,b,r,tape_graph_iff.mpr dec,put,hit⟩)
    obtain ⟨j,n,jw,nw,around⟩ := closed _ _ rr bY bad
    obtain ⟨d,dw,rows⟩ := row_input_bound (i := i) grid jw
    obtain ⟨m,mw,nm,dm⟩ := two_lengths nw dw
    refine ⟨j,m,jw,mw,?_⟩
    intro a' c' ar' cY' aa near hit
    obtain ⟨w',b',r',dec',put',last⟩ := (s.2 _ _ ar' cY').mp hit
    have desc := tape_graph_iff.mp dec'
    obtain ⟨ww,bb⟩ := tape_prefix pair cm ((byr _).mp cY') mw dec desc near
    have rr' : real M r' := (M.laws.power_spec _ _).mpr (fun _ h => ((put' _).mp h).1)
    refine around _ _ rr' ((byr _).mpr desc.2.1) ?_ (fun k kn => bb _ (nm _ kn)) last
    exact put_row_prefix grid jw put put' aa (fun k j kn e => ww _ (dm _ (rows _ _ kn e)))
  intro a ar
  constructor
  · rintro ⟨c,cY,hit⟩
    obtain ⟨w,b,r,dec,put,e⟩ := (s.2 _ _ ar cY).mp hit
    have d := tape_graph_iff.mp dec
    exact ⟨w,b,r,d.1,(byr _).mpr d.2.1,put,e⟩
  · rintro ⟨w,b,r,wr,bY,p,e⟩
    obtain ⟨c,cm,dec⟩ := tape_encode pair wr ((byr _).mp bY)
    refine ⟨c,(byr _).mpr cm,?_⟩
    exact (s.2 _ _ ar ((byr _).mpr cm)).mpr ⟨w,b,r,tape_graph_iff.mpr dec,p,e⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
