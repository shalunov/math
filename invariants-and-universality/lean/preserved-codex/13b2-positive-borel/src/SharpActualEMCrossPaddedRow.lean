import SharpActualEMCrossHull
import SharpActualEMFiniteHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Retain the assignment on the whole internal read prefix. Filling the
remaining slots with the empty set puts the resulting graph in the hull. -/
private theorem emCrossPaddedAssignment {V : ZFCModel.{0}} {X N a b : V.obj}
    (cl : SharpEMMountClosure V N) (oh : V.sub V.omega N) (xn : V.sub X N)
    (zx : V.mem V.empty X) (am : V.Map a V.omega X) (bo : V.mem b V.omega) :
    ∃ q, V.mem q N ∧ V.Map q V.omega X ∧ sharpAssignmentAgree V b a q := by
  obtain ⟨q,r⟩ := V.relate V.omega X (push a (push b (V.env V.empty)))
    (fun s => (V.mem (s 0) (s 3) ∧ V.atPair (s 2) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 3) ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega X q (fun h y => (V.mem h b ∧ V.atPair a h y) ∨
    (¬ V.mem h b ∧ y = V.empty)) at r
  obtain ⟨qm,_⟩ := r.map (fun h hw => by
    by_cases hb : V.mem h b
    · exact ⟨_,(am.2 _ hw).1,.inl ⟨hb,(am.2 _ hw).2⟩,
        fun _ _ p => p.elim (fun t => (map_at am t.2).symm) (fun t => (t.1 hb).elim)⟩
    · exact ⟨_,zx,.inr ⟨hb,rfl⟩,
        fun _ _ p => p.elim (fun t => (hb t.1).elim) And.right⟩)
  have qn := sharp_actual_em_hull_padded_map cl oh bo qm
    (fun _ hw => xn _ (qm.2 _ hw).1)
    (fun _ hw hb => (r.2 _ _ hw zx).mpr (.inr ⟨hb,rfl⟩))
  refine ⟨q,qn,qm,fun h y hb => ?_⟩
  have hw := V.omega_ord.1 _ bo _ hb
  exact ⟨fun p => (r.2 h y hw (pair_domain am p).2).mpr (.inl ⟨hb,p⟩),
    fun p => ((r.2 h y hw (pair_domain qm p).2).mp p).elim And.right
      (fun no => (no.1 hb).elim)⟩

/-- One literal code and one assignment in the hull define the row in
both frames. The assignment stocks need only contain the maps in N. -/
theorem sharp_actual_em_cross_padded_row {V : ZFCModel.{0}} {A X Y x N : V.obj}
    (J K : SharpTruthFrame V X A) (jr : SharpFrameRootSyntax J) (kr : SharpFrameRootSyntax K)
    (codes : SharpEMParserRoots V J.C) (eq : K.C = J.C) (seed : ∃ a, V.mem a J.E)
    (lit : sharpLiteralMarkedDef V A X Y) (xy : V.mem x Y)
    (cl : SharpEMMountClosure V N) (oh : V.sub V.omega N) (xn : V.sub X N)
    (zx : V.mem V.empty X) (jc : ∀ a, V.mem a N → V.Map a V.omega X → V.mem a J.E)
    (kc : ∀ a, V.mem a N → V.Map a V.omega X → V.mem a K.E) :
    ∃ c a, V.mem c J.C ∧ V.mem a N ∧ V.mem a J.E ∧ V.mem a K.E ∧
      sharpFrameDefines J c a x ∧ sharpFrameDefines K c a x := by
  obtain ⟨c,a,cc,ae,row⟩ := (sharp_actual_em_frame_rows J jr codes seed lit x).mp xy
  obtain ⟨P,e,k,i,pp,em,km,io,rfl,rank,grammar,allC⟩ := codes.valid c cc
  obtain ⟨B,b,ib,bo,sub,reads⟩ := sharp_rooted_literal_reads pp em km grammar rank io
  obtain ⟨q,qn,qm,ag⟩ := emCrossPaddedAssignment cl oh xn zx (J.env a ae) bo
  have stock (u) (ub : V.mem u B) : V.mem (V.ordered (V.ordered e k) u) J.C :=
    allC u (V.omega_ord.1 _ bo _ (sub _ ub))
  have transfer (F : SharpTruthFrame V X A) (fr : SharpFrameRootSyntax F)
      (fc : F.C = J.C) (qf : V.mem q F.E) :
      sharpFrameDefines F (V.ordered (V.ordered e k) i) q x := by
    have stock' (u) (ub : V.mem u B) : V.mem (V.ordered (V.ordered e k) u) F.C :=
      fc.symm ▸ stock u ub
    obtain ⟨R,matchR,rr⟩ := sharp_marked_root_frame_match J F jr fr stock stock' bo
      (fun _ _ _ _ _ _ => Iff.rfl)
      (fun _ _ _ ub h => (reads _ _ _ ub h).2.1) (fun _ _ _ ub h => (reads _ _ _ ub h).2.2)
    exact (sharp_frame_rows_agree J F matchR cc (stock' _ ib) ae qf (rr _ ib) ag x).mp row
  have qj := jc q qn qm
  have qk := kc q qn qm
  exact ⟨_,q,cc,qn,qj,qk,transfer J jr rfl qj,transfer K kr eq qk⟩

end IU13B2.Dyadic.InternalTree.Loom
