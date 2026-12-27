import IU11122Lookup

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen


theorem moved_agrees {D' F' : (𝓔).obj} (jp : V.Product V.omega V.omega J) (ofst : Offsets V k s J l ρ)
    (bits : BitStream 𝓔 (ι k) (ι J) (ι l) F' D') (mf : (𝓔).Map F' (ι j) (𝓔).two)
    (sj : V.sub s j) (us : V.sub u s) (slots : OnSlots V ρ u w)
    (mz : V.Map z u V.two) (mv : V.Map v w V.two) (shift : Moved V ρ u z v) :
    (𝓔).sub (ι v) D' ↔ ∀ i, V.mem i u → (𝓔).atPair F' (ι i) (ι (V.app z i)) := by
  have mcv := check_map P gen mv
  rw [check_two P gen] at mcv
  have sub : (𝓔).sub (ι w) (ι J) := by
    intro a ma
    obtain ⟨b,mb,rfl⟩ := (old_members P gen w _).mp ma
    obtain ⟨_,_,ea⟩ := (slots _).mp mb
    exact (old_iff P gen _ _).mpr (pair_domain ofst.2.1 ea).2
  rw [graph_sub mcv bits.1 sub]
  have agree (i a) (hi : V.mem i u) (ea : V.atPair ρ i a) :
      (𝓔).app D' (ι a) = (𝓔).app (ι v) (ι a) ↔ (𝓔).atPair F' (ι i) (ι (V.app z i)) := by
    have ma := (slots _).mpr ⟨i,hi,ea⟩
    obtain ⟨b,c,eb,zc,vc⟩ := shift _ hi
    have eq := (map_at ofst.2.1 eb).symm.trans (map_at ofst.2.1 ea)
    subst b
    rw [bits_at P gen jp ofst bits (us _ hi) ea,check_app P gen mv ma,
      map_at mv vc,map_at mz zc]
    exact ⟨fun h => h ▸ (mf.2 (ι i) ((old_iff P gen _ _).mpr (sj _ (us _ hi)))).2,map_at mf⟩
  constructor
  · intro h i hi
    have ea := (ofst.2.1.2 _ (us _ hi)).2
    exact (agree _ _ hi ea).mp (h (ι _) ((old_iff P gen _ _).mpr ((slots _).mpr ⟨i,hi,ea⟩)))
  · intro h a ma
    obtain ⟨b,mb,rfl⟩ := (old_members P gen w _).mp ma
    obtain ⟨i,hi,ea⟩ := (slots _).mp mb
    exact (agree _ _ hi ea).mpr (h i hi)

theorem matches_hit {D' F' : (𝓔).obj} (jp : V.Product V.omega V.omega J) (ofst : Offsets V k s J l ρ)
    (bits : BitStream 𝓔 (ι k) (ι J) (ι l) F' D') (mf : (𝓔).Map F' (ι j) (𝓔).two)
    (sj : V.sub s j) (us : V.sub u s) (tr : Translation V ρ u T w t)
    (mt : V.Map T m Y) (hi : V.mem i m)
    (maps : ∀ z, V.mem z (V.app T i) → V.Map z u V.two) :
    Matches 𝓔 D' (ι t) (ι i) ↔ Hit 𝓔 F' (ι u) (ι T) (ι i) := by
  rw [extension_hit P gen F' mt (mt.2 _ hi).2 (show V.sub u u from fun _ h => h) maps]
  constructor
  · rintro ⟨v,ev,hv⟩
    obtain ⟨_,a,_,rfl⟩ := edge_from_ground P gen ev
    obtain ⟨ma,e,z,ee,mz,shift⟩ := (tr.2 i a).mp ((old_edge P gen _ _ _).mp ev)
    rw [← map_at mt ee] at mz
    exact ⟨z,mz,(moved_agrees P gen jp ofst bits mf sj us tr.1 (maps _ mz) ma shift).mp hv⟩
  · rintro ⟨z,mz,eq⟩
    obtain ⟨a,ma,shift⟩ := move_assignment ofst us tr.1 (maps _ mz)
    have e := (tr.2 i a).mpr ⟨ma,_,z,(mt.2 _ hi).2,mz,shift⟩
    exact ⟨ι a,(old_edge P gen _ _ _).mpr e,
      (moved_agrees P gen jp ofst bits mf sj us tr.1 (maps _ mz) ma shift).mpr eq⟩

theorem stream_lookup {D' F' : (𝓔).obj} (lx : Lexicon V J A L) (ser : Serialized V k J L s d U Z l ρ e)
    (bits : BitStream 𝓔 (ι k) (ι J) (ι l) F' D') (mf : (𝓔).Map F' (ι j) (𝓔).two)
    (sj : V.sub s j) (tab : Tables V s y c ν q h d f U H) (pack : Packed V d U H Z)
    {W' : (𝓔).obj} (ev : Eval 𝓔 F' (ι d) (ι U) (ι Z) W') :
    ∀ n, (𝓔).mem n (𝓔).omega → Lookup 𝓔 (ι L) (ι e) D' n ((𝓔).app W' n) := by
  intro n mn
  obtain ⟨r,mr,rfl⟩ := (old_members P gen V.omega _).mp mn
  obtain ⟨a,ra,eq,_⟩ := ev.2 _ mn
  obtain ⟨_,mz⟩ := pack.graphs
  obtain ⟨_,rows⟩ := pack.rows
  rw [check_app P gen tab.dy.map mr,check_app P gen tab.supports mr,check_app P gen mz mr] at ra
  rw [check_app P gen tab.dy.map mr] at eq
  obtain ⟨w,t,dt,tr⟩ := decode_serialized ser tab pack mr
  have hm (i) (hi : (𝓔).mem i (ι (V.app d r))) :
      Matches 𝓔 D' (ι t) i ↔ Hit 𝓔 F' (ι (V.app U r)) (ι (V.app Z r)) i := by
    obtain ⟨i,hii,rfl⟩ := (old_members P gen _ _).mp hi
    exact matches_hit P gen lx.1.1 ser.1 bits mf sj (tab.finite _ mr).1 tr (rows _ mr).1 hii
      (fun z m => ((pack.finite _ mr).2 _ hii |>.2 z m).1)
  exact ⟨_,_,_,a,check_digit P gen dt,
    ⟨ra.1,ra.2.1.imp_right (hm _ ra.1).mpr,fun i hi h => ra.2.2 i hi ((hm i hi).mp h)⟩,eq⟩

end
end IU11122
