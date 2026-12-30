import SharpActualEMTicketFrameDef
import SharpActualEMTicketValuePrelude

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B U C E S c : V.obj}

/-- The whole internal code stock is shared across all literal frames. -/
theorem sharp_actual_em_internal_frame_codes (D : SharpEMDecoder V)
    (frame : sharpEMTicketFrame V B U C E S) : C = D.C := by
  obtain ⟨G,P,syn,_,rfl,_,_⟩ := frame
  have eq : P = D.P := V.laws.ext _ _ fun x => (syn.1 x).trans (D.literal.1 x).symm
  subst P
  exact V.laws.ext _ _ fun x => (syn.2.1 x).trans (D.literal.2.1 x).symm

/-- Choose the bound from the rooted syntax alone, before the level,
mark, frame and both assignments. Reads and child closure are bounded
only for the rooted part of the program. The bound can be any natural
in the model, including an externally nonstandard natural. -/
theorem sharp_actual_em_internal_prefix_decoder (D : SharpEMDecoder V) (cc : V.mem c D.C) :
    ∃ n, V.mem n V.omega ∧ ∀ B U C E S, sharpEMTicketFrame V B U C E S →
      V.mem c C ∧ ∀ g h, V.Map g V.omega U → V.Map h V.omega U →
        (∀ i, V.mem i n → V.app g i = V.app h i) →
        (V.atPair S c g ↔ V.atPair S c h) := by
  obtain ⟨e,k,i,em,km,iw,rfl,ranks,grammar⟩ := (D.literal.2.1 c).mp cc
  obtain ⟨L,n,il,nw,ln,reads⟩ :=
    sharp_rooted_literal_reads D.literal.1 em km grammar ranks iw
  refine ⟨n,nw,?_⟩
  rintro B U _ _ _ ⟨G,P,syn,full,rfl,rfl,rfl⟩
  have eq : P = D.P := V.laws.ext _ _ fun x => (syn.1 x).trans (D.literal.1 x).symm
  subst P
  have code (j : V.obj) (jl : V.mem j L) : V.mem (V.ordered (V.ordered e k) j) G.C :=
    (syn.2.1 _).mpr ⟨e,k,j,em,km,V.omega_ord.1 _ nw _ (ln _ jl),rfl,ranks,grammar⟩
  obtain ⟨R,hR,roots⟩ := sharp_same_frame_root_match G syn
    (fun j jl => ⟨code j jl,code j jl⟩) nw (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ jl read => (reads _ _ _ jl read).2)
  refine ⟨code i il,fun g h gm hm agree =>
    sharp_paired_frame_truth G G hR (code i il) (code i il)
      ((full _).mpr gm) ((full _).mpr hm) (roots i il) ?_⟩
  intro j y jn
  have jw := V.omega_ord.1 _ nw _ jn
  have same := agree j jn
  exact ⟨fun gy => (same.symm.trans (map_at gm gy)) ▸ (hm.2 _ jw).2,
    fun hy => (same.trans (map_at hm hy)) ▸ (gm.2 _ jw).2⟩

theorem sharp_actual_em_internal_prefix (frame : sharpEMTicketFrame V B U C E S)
    (cc : V.mem c C) :
    ∃ n, V.mem n V.omega ∧ ∀ g h, V.Map g V.omega U → V.Map h V.omega U →
      (∀ i, V.mem i n → V.app g i = V.app h i) →
      (V.atPair S c g ↔ V.atPair S c h) := by
  obtain ⟨D⟩ := sharp_actual_em_decoder V
  have dc : V.mem c D.C := sharp_actual_em_internal_frame_codes D frame ▸ cc
  obtain ⟨n,nw,r⟩ := sharp_actual_em_internal_prefix_decoder D dc
  exact ⟨n,nw,(r _ _ _ _ _ frame).2⟩

end IU13B2.Dyadic.InternalTree.Loom
