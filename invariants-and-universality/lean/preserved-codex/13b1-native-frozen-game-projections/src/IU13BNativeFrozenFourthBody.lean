import IU13BNativeFrozenNORProjection
import IU13BNativeAbsorbRealTrack

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.Skipped IU13B2.Dyadic.StemCode

variable {M : ZFCModel.{0}}
variable {q π i Y T : M.obj}

/-- Absorb one Cantor witness into the existing Baire tape, retaining
only the original packed first tracks as the base. Every tape is
internally decoded, and truncation of the fixed original overwrite
depends on true internally finite prefix bounds. -/
theorem frozen_absorb_real_track_closed (pair : Pairing M q) (grid : Grid M π) (i : M.obj)
    (byr : Baire M Y) (closed : Rank.Height.closed M Y T) :
    ∃ S, M.Rel (M.power M.omega) Y S (Combined M M.omega M.empty M.one q π i T) ∧ Rank.Height.closed M Y S ∧
      ∀ a, real M a → ((∃ c, M.mem c Y ∧ M.atPair S a c) ↔
        ∃ w b r, real M w ∧ M.mem b Y ∧ PutRow M M.omega π i a w r ∧ M.atPair T r b) := by
  obtain ⟨S,s⟩ := M.relate (M.power M.omega) Y
    (push M.omega (push M.empty (push M.one (push q (push π (push i (M.env T)))))))
    (fun v => Combined M (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 0) (v 1))
    (by unfold Combined TapeGraph PutRow PairAt Address; sets16410)
  change M.Rel (M.power M.omega) Y S
    (Combined M M.omega M.empty M.one q π i T) at s
  refine ⟨S,s,?_ ,?_⟩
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


variable {E : ZFCModel.{0}} {A L K R f I z B D x : M.obj}

/-- Simultaneous original and freshly rebuilt bodies with the SAME
frozen circuit, NOR label codebook, three-track base grid and
fourth-track Baire pairing. The receiving body classifies new tapes
by the actual frozen formulas, not by images of old evaluated sets. -/
theorem frozen_fourth_two_worlds
    (e : Inclusion M E) (program : Circuit M A L R f) (book : Codebook M A I z B D)
    (root : M.mem x A) (grid : Grid M π) (pair : Pairing M q)
    (i : M.obj) (sign : Bool) :
    ∃ Y T S Y' T' S',
      Baire M Y ∧
      M.Rel (M.power M.omega) Y T (FrozenTest M A I z B D L K x sign) ∧
      Rank.Height.closed M Y T ∧
      M.Rel (M.power M.omega) Y S (Combined M M.omega M.empty M.one q π i T) ∧
      Rank.Height.closed M Y S ∧
      Baire E Y' ∧
      E.Rel (E.power E.omega) Y' T'
        (FrozenTest E (e.j A) (e.j I) (e.j z) (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) sign) ∧
      Rank.Height.closed E Y' T' ∧
      E.Rel (E.power E.omega) Y' S' (Combined E E.omega E.empty E.one (e.j q) (e.j π) (e.j i) T') ∧
      Rank.Height.closed E Y' S' := by
  obtain ⟨Y,T,byr,rel,base⟩ := frozen_raw_relation (L := L) (K := K) book root sign
  obtain ⟨S,c,sc,_⟩ := frozen_absorb_real_track_closed pair grid i byr base
  obtain ⟨Y',T',byr',base',rel',_⟩ := exact_frozen_projection_rebuild
    (K := K) e book program root sign
  obtain ⟨S',c',sc',_⟩ := frozen_absorb_real_track_closed
    (pairing_image e pair) (grid_up grid e) (e.j i) byr' base'
  exact ⟨Y,T,S,Y',T',S',byr,rel,base,c,sc,byr',rel',base',c',sc'⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
