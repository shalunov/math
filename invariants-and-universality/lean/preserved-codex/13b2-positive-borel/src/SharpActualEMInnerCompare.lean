import SharpActualEMInnerStock
import SharpMarkedRootFrameMatch
import SharpActualEMGrammarHeads

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/- Verbatim theorem from SharpMarkedRowTicket.lean, lines 17–68.
   The definition of sharpSyntaxFingerprint is already imported. -/
theorem sharp_actual_syntax_fingerprint {e i C b : V.obj} (iC : V.mem i C)
    (bω : V.mem b V.omega) (sC : V.sub C b)
    (read : ∀ t u v, V.mem u C → sharpTagAt V e t u v →
      V.mem t (sharpTag V 8) ∧ V.mem v b ∧ (V.mem t (sharpChildrenTags V) → V.mem v C)) :
    ∃ D, sharpSyntaxFingerprint V e i C b D := by
  obtain ⟨X,p⟩ := V.cartesian C b
  obtain ⟨Y,q⟩ := V.cartesian (sharpTag V 8) X
  obtain ⟨D,rD⟩ := V.cut Y (V.env e)
    (fun s => ∃ t u v, s 0 = V.ordered t (V.ordered u v) ∧ sharpTagAt V (s 1) t u v)
    (by
      apply D.some
      apply D.some
      apply D.some
      apply D.both
      · change V.D (fun s => s 3 = V.ordered (s 2) (V.ordered (s 1) (s 0)))
        have defn : V.D (fun s => ∃ m, m = V.ordered (s 1) (s 0) ∧
            s 3 = V.ordered (s 2) m) :=
          D.some ((D.orderedEq V 0 2 1).both (D.orderedEq V 4 3 0))
        exact D.congr defn (fun s => ⟨fun ⟨m,h,g⟩ => by subst m; exact g,fun h => ⟨_,rfl,h⟩⟩)
      · unfold sharpTagAt
        exact D.some ((D.atPair V 5 3 0).both (D.atPair V 0 2 1)))
  change ∀ z, V.mem z D ↔ V.mem z Y ∧
    ∃ t u v, z = V.ordered t (V.ordered u v) ∧ sharpTagAt V e t u v at rD
  have grid (t u v : V.obj) : V.mem (V.ordered t (V.ordered u v)) Y ↔
      V.mem t (sharpTag V 8) ∧ V.mem u C ∧ V.mem v b := by
    rw [q]
    constructor
    · rintro ⟨t',a,ht,ax,eq⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨u',v',hu,hv,eq⟩ := (p _).mp ax
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨ht,hu,hv⟩
    · rintro ⟨ht,hu,hv⟩
      exact ⟨_,_,ht,(p _).mpr ⟨_,_,hu,hv,rfl⟩,rfl⟩
  have rr (t u v : V.obj) : V.mem (V.ordered t (V.ordered u v)) D ↔
      (V.mem t (sharpTag V 8) ∧ V.mem u C ∧ V.mem v b) ∧ sharpTagAt V e t u v := by
    rw [rD,grid]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t',u',v',eq,h⟩
      obtain ⟨rfl,eq'⟩ := ordered_inj (M := V) eq
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
      exact h
    · exact fun h => ⟨_,_,_,rfl,h⟩
  refine ⟨D,iC,bω,sC,?_,?_⟩
  · intro t u v hu
    exact ⟨fun h => let ⟨ht,hv,_⟩ := read _ _ _ hu h; (rr _ _ _).mpr ⟨⟨ht,hu,hv⟩,h⟩,
      fun h => ((rr _ _ _).mp h).2⟩
  · intro t u v h
    obtain ⟨⟨ht,hu,hv⟩,hr⟩ := (rr _ _ _).mp h
    exact ⟨ht,hu,hv,(read _ _ _ hu hr).2.2⟩

variable {I : V.obj → Prop} {A U K C E S c : V.obj} {v : Nat → V.obj}

/-- Both the replacement root and the needed assignment prefix are fixed
from syntax before any carrier, frame, assignment stock, or truth set. -/
theorem sharp_actual_em_inner_compare_prefix (G : SharpEMGrammarAt V A v K)
    (D : SharpEMDecoder V) (cc : V.mem c D.C) :
    ∃ d b, V.mem d (v 0) ∧ V.mem b V.omega ∧
      ∀ U (J : SharpTruthFrame V U A), SharpFrameRootSyntax J → J.C = v 0 →
        ∀ C E S, sharpEMTicketFrame V A U C E S → V.mem c C ∧
          ∀ f g, V.Map f V.omega U → V.mem g J.E → sharpAssignmentAgree V b f g →
            (V.atPair S c f ↔ V.atPair J.S d g) := by
  obtain ⟨e,k,i,em,km,iw,rfl,ranks,grammar⟩ := (D.literal.2.1 c).mp cc
  obtain ⟨B,b,ib,bw,sub,reads⟩ := sharp_rooted_literal_reads D.literal.1 em km grammar ranks iw
  obtain ⟨H,fp⟩ := sharp_actual_syntax_fingerprint ib bw sub reads
  obtain ⟨e',k',fp',codes⟩ := G.codes.realize D.P e k i B b H D.literal.1 em km ranks grammar fp
  have same (t u z : V.obj) (ub : V.mem u B) :
      sharpTagAt V e t u z ↔ sharpTagAt V e' t u z :=
    (fp.2.2.2.1 _ _ _ ub).trans (fp'.2.2.2.1 _ _ _ ub).symm
  refine ⟨_,b,codes i ib,bw,?_⟩
  rintro U J js jc _ _ _ ⟨N,P,syn,full,rfl,rfl,rfl⟩
  have eq : P = D.P := V.laws.ext _ _ fun x => (syn.1 x).trans (D.literal.1 x).symm
  subst P
  have nc (u : V.obj) (ub : V.mem u B) : V.mem (V.ordered (V.ordered e k) u) N.C :=
    (syn.2.1 _).mpr ⟨e,k,u,em,km,V.omega_ord.1 _ bw _ (sub _ ub),rfl,ranks,grammar⟩
  have dc (u : V.obj) (ub : V.mem u B) : V.mem (V.ordered (V.ordered e' k') u) J.C :=
    jc.symm ▸ codes u ub
  obtain ⟨R,matchR,rr⟩ := sharp_marked_root_frame_match N J (sharp_root_syntax_of_literal syn) js
    nc dc bw (fun _ _ _ _ ub _ => same _ _ _ ub)
    (fun _ _ _ ub tag => (reads _ _ _ ub tag).2.1)
    (fun _ _ _ ub tag => (reads _ _ _ ub ((same _ _ _ ub).mpr tag)).2.2)
  exact ⟨nc i ib,fun f g fm ge ag => sharp_paired_frame_truth N J matchR (nc _ ib) (dc _ ib)
    ((full f).mpr fm) ge (rr _ ib) ag⟩

/-- One representative for all carriers and frames. The literal assignment
is unchanged whenever it already belongs to the inner stock. -/
theorem sharp_actual_em_inner_compare_all (G : SharpEMGrammarAt V A v K)
    (D : SharpEMDecoder V) (cc : V.mem c D.C) :
    ∃ d, V.mem d (v 0) ∧
      ∀ U (J : SharpTruthFrame V U A), SharpFrameRootSyntax J → J.C = v 0 →
        ∀ C E S, sharpEMTicketFrame V A U C E S → V.mem c C ∧
          ∀ g, V.mem g J.E → (V.atPair S c g ↔ V.atPair J.S d g) := by
  obtain ⟨d,_,dv,_,read⟩ := sharp_actual_em_inner_compare_prefix G D cc
  refine ⟨d,dv,fun U J js jc C E S cut => ?_⟩
  obtain ⟨nc,r⟩ := read U J js jc C E S cut
  exact ⟨nc,fun g ge => r g g (J.env _ ge) ge (fun _ _ _ => Iff.rfl)⟩

theorem sharp_actual_em_inner_compare (_Z : SharpActualInnerZF V I)
    (G : SharpEMGrammarAt V A v K) (J : SharpTruthFrame V U A)
    (js : SharpFrameRootSyntax J) (jc : J.C = v 0)
    (_full : ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U)
    (_seed : ∃ a, V.mem a J.E) (_uc : I U) (cut : sharpEMTicketFrame V A U C E S) :
    ∀ c, V.mem c C → ∃ d, V.mem d J.C ∧ ∀ g, V.mem g J.E →
      (V.atPair S c g ↔ V.atPair J.S d g) := by
  intro c cc
  obtain ⟨D⟩ := sharp_actual_em_decoder V
  obtain ⟨d,dv,r⟩ := sharp_actual_em_inner_compare_all G D
    (show V.mem c D.C from sharp_actual_em_internal_frame_codes D cut ▸ cc)
  exact ⟨d,jc.symm ▸ dv,(r U J js jc C E S cut).2⟩

/-- An inner root is already an ambient literal code. Its entire rooted
scope can be matched using the original program and rank map. -/
theorem sharp_actual_em_inner_same (G : SharpEMGrammarAt V A v K) (cc : V.mem c (v 0))
    (J : SharpTruthFrame V U A) (js : SharpFrameRootSyntax J) (jc : J.C = v 0)
    (cut : sharpEMTicketFrame V A U C E S) :
    V.mem c C ∧ ∀ g, V.mem g J.E → (V.atPair S c g ↔ V.atPair J.S c g) := by
  obtain ⟨N,P,syn,full,rfl,rfl,rfl⟩ := cut
  obtain ⟨P',e,k,i,pp,em,km,iw,rfl,ranks,grammar,allC⟩ := G.codes.valid c cc
  have eq : P' = P := V.laws.ext _ _ fun x => (pp x).trans (syn.1 x).symm
  subst P'
  obtain ⟨B,b,ib,bw,sub,reads⟩ := sharp_rooted_literal_reads syn.1 em km grammar ranks iw
  have nc (u : V.obj) (ub : V.mem u B) : V.mem (V.ordered (V.ordered e k) u) N.C :=
    (syn.2.1 _).mpr ⟨e,k,u,em,km,V.omega_ord.1 _ bw _ (sub _ ub),rfl,ranks,grammar⟩
  have dc (u : V.obj) (ub : V.mem u B) : V.mem (V.ordered (V.ordered e k) u) J.C :=
    jc.symm ▸ allC u (V.omega_ord.1 _ bw _ (sub _ ub))
  obtain ⟨R,matchR,rr⟩ := sharp_marked_root_frame_match N J (sharp_root_syntax_of_literal syn) js
    nc dc bw (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ ub tag => (reads _ _ _ ub tag).2.1)
    (fun _ _ _ ub tag => (reads _ _ _ ub tag).2.2)
  exact ⟨nc i ib,fun g ge => sharp_paired_frame_truth N J matchR (nc _ ib) (dc _ ib)
    ((full g).mpr (J.env _ ge)) ge (rr _ ib) (fun _ _ _ => Iff.rfl)⟩

end IU13B2.Dyadic.InternalTree.Loom
