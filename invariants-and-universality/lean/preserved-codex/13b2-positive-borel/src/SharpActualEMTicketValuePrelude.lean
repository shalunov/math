import SharpActualEMTicketR3Prelude
import SharpActualEMCompiler
import SharpRootedLiteralReads
import SharpPairedFrameTruth

-- Layer 16, SharpMarkedFiniteTicket.lean, lines 3–103.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Par P : V.obj}

theorem sharp_same_frame_root_match (G : SharpTruthFrame V U Par)
    (syn : sharpLiteralSyntax V P G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy)
    {C b e k e' k' : V.obj}
    (codes : ∀ i, V.mem i C →
      V.mem (V.ordered (V.ordered e k) i) G.C ∧ V.mem (V.ordered (V.ordered e' k') i) G.C)
    (hb : V.mem b V.omega)
    (exact : ∀ t i j, V.mem i C →
      (sharpTagAt V e t i j ↔ sharpTagAt V e' t i j))
    (bounds : ∀ t i j, V.mem i C → sharpTagAt V e t i j →
      V.mem j b ∧ (V.mem t (sharpChildrenTags V) → V.mem j C)) :
    ∃ R, SharpFrameMatch V G G R b ∧ ∀ i, V.mem i C →
      V.atPair R (V.ordered (V.ordered e k) i) (V.ordered (V.ordered e' k') i) := by
  let c (i : V.obj) := V.ordered (V.ordered e k) i
  let d (i : V.obj) := V.ordered (V.ordered e' k') i
  obtain ⟨R,rr⟩ := V.relate G.C G.C (push C (push (V.ordered e k) (V.env (V.ordered e' k'))))
    (fun s => ∃ i, V.mem i (s 2) ∧ s 0 = V.ordered (s 3) i ∧ s 1 = V.ordered (s 4) i)
    (by int16410)
  change V.Rel G.C G.C R (fun u v => ∃ i, V.mem i C ∧ u = c i ∧ v = d i) at rr
  have recover (u v : V.obj) (h : V.atPair R u v) :
      ∃ i, V.mem i C ∧ u = c i ∧ v = d i :=
    (rr.2 _ _ (emCompiler_sharp_rel_bound_cross rr h).1 (emCompiler_sharp_rel_bound_cross rr h).2).mp h
  have add (i : V.obj) (hi : V.mem i C) :
      V.atPair R (c i) (d i) := (rr.2 _ _ (codes i hi).1 (codes i hi).2).mpr ⟨i,hi,rfl,rfl⟩
  obtain ⟨_,_,el,er,ml,mr,mk,fl,fr,bdy⟩ := syn
  have each (t : V.obj) (X : V.obj) (xR : V.Rel G.C V.omega X (sharpRootRead V t))
      (u v : V.obj) (h : V.atPair R u v) (j : V.obj) :
      V.atPair X u j ↔ V.atPair X v j := by
    obtain ⟨i,hi,rfl,rfl⟩ := recover _ _ h
    have qr (jω : V.mem j V.omega) :=
      (xR.2 _ _ (codes _ hi).1 jω).trans
        ((emCompiler_sharp_literal_root_read V e k i t j).trans ((exact _ _ _ hi).trans
          ((emCompiler_sharp_literal_root_read V e' k' i t j).symm.trans (xR.2 _ _ (codes _ hi).2 jω).symm)))
    exact ⟨fun a => (qr (emCompiler_sharp_rel_bound_cross xR a).2).mp a,
      fun a => (qr (emCompiler_sharp_rel_bound_cross xR a).2).mpr a⟩
  have bounded (t : V.obj) (X : V.obj) (xR : V.Rel G.C V.omega X (sharpRootRead V t))
      (u v j : V.obj) (h : V.atPair R u v) (read : V.atPair X u j) : V.mem j b := by
    obtain ⟨i,hi,rfl,rfl⟩ := recover _ _ h
    have h := (xR.2 _ _ (codes _ hi).1 (emCompiler_sharp_rel_bound_cross xR read).2).mp read
    exact (bounds _ _ _ hi ((emCompiler_sharp_literal_root_read V e k i t j).mp h)).1
  have matchChild (t : V.obj) (tC : V.mem t (sharpChildrenTags V)) (X : V.obj)
      (xR : V.Rel G.C G.C X (sharpChildRead V t)) :
      sharpCodeChildMatch V R G.C G.C X X := by
    constructor
    · intro u v q uv uq
      obtain ⟨i,hi,rfl,rfl⟩ := recover _ _ uv
      obtain ⟨j,rfl,read⟩ := (emCompiler_sharp_literal_child_read V e k i t q).mp
        ((xR.2 _ _ (codes _ hi).1 (emCompiler_sharp_rel_bound_cross xR uq).2).mp uq)
      have hj := (bounds _ _ _ hi read).2 tC
      exact ⟨d j,(codes _ hj).2,(xR.2 _ _ (codes _ hi).2 (codes _ hj).2).mpr
        ((emCompiler_sharp_literal_child_read V e' k' i t _).mpr ⟨j,rfl,(exact _ _ _ hi).mp read⟩),add _ hj⟩
    · intro u v q uv vq
      obtain ⟨i,hi,rfl,rfl⟩ := recover _ _ uv
      obtain ⟨j,rfl,read⟩ := (emCompiler_sharp_literal_child_read V e' k' i t q).mp
        ((xR.2 _ _ (codes _ hi).2 (emCompiler_sharp_rel_bound_cross xR vq).2).mp vq)
      have r := (exact _ _ _ hi).mpr read
      have hj := (bounds _ _ _ hi r).2 tC
      exact ⟨c j,(codes _ hj).1,(xR.2 _ _ (codes _ hi).1 (codes _ hj).1).mpr
        ((emCompiler_sharp_literal_child_read V e k i t _).mpr ⟨j,rfl,r⟩),add _ hj⟩
  refine ⟨R,⟨hb,each _ _ el,each _ _ er,each _ _ ml,each _ _ mr,each _ _ mk,?_,
    matchChild _ (sharp_child_tags V).1 _ fl,matchChild _ (sharp_child_tags V).2.1 _ fr,
    matchChild _ (sharp_child_tags V).2.2 _ bdy⟩,add⟩
  intro u v h j rd
  rcases rd with rd|rd|rd|rd|rd
  · exact bounded _ _ el _ _ _ h rd
  · exact bounded _ _ er _ _ _ h rd
  · exact bounded _ _ ml _ _ _ h rd
  · exact bounded _ _ mr _ _ _ h rd
  · exact bounded _ _ mk _ _ _ h rd

theorem sharp_root_truth_finite_ticket (G : SharpTruthFrame V U Par)
    (syn : sharpLiteralSyntax V P G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy)
    (c a : V.obj) (hc : V.mem c G.C) (ha : V.mem a G.E) :
    ∃ e k i C b r, V.mem i C ∧ c = V.ordered (V.ordered e k) i ∧
      V.mem b V.omega ∧ V.sub C b ∧ V.Map r b U ∧ sharpAssignmentAgree V b a r ∧
      (∀ t u v, V.mem u C → sharpTagAt V e t u v →
        V.mem t (sharpTag V 8) ∧ V.mem v b ∧
        (V.mem t (sharpChildrenTags V) → V.mem v C)) ∧
      ∀ e' k' a', V.mem a' G.E → sharpAssignmentAgree V b a' r →
        (∀ u, V.mem u C → V.mem (V.ordered (V.ordered e' k') u) G.C) →
        (∀ t u v, V.mem u C → (sharpTagAt V e t u v ↔ sharpTagAt V e' t u v)) →
        (V.mem (V.ordered c a) G.S ↔
          V.mem (V.ordered (V.ordered (V.ordered e' k') i) a') G.S) := by
  obtain ⟨e,k,i,em,km,iω,rfl,ranks,grammar⟩ := (syn.2.1 _).mp hc
  obtain ⟨C,b,iC,bω,sC,read⟩ := sharp_rooted_literal_reads syn.1 em km grammar ranks iω
  obtain ⟨r,rm,ag⟩ := sharp_assignment_prefix (G.env _ ha) bω
  refine ⟨e,k,i,C,b,r,iC,rfl,bω,sC,rm,ag,read,?_⟩
  intro e' k' a' ha' ag' nc same
  have oc (u : V.obj) (uC : V.mem u C) : V.mem (V.ordered (V.ordered e k) u) G.C :=
    (syn.2.1 _).mpr ⟨e,k,u,em,km,V.omega_ord.1 _ bω _ (sC _ uC),rfl,ranks,grammar⟩
  obtain ⟨R,hR,roots⟩ := sharp_same_frame_root_match G syn
    (fun u hu => ⟨oc u hu,nc u hu⟩) bω same (fun t u v hu er => (read t u v hu er).2)
  exact sharp_paired_frame_truth G G hR hc (nc _ iC) ha ha' (roots _ iC)
    (fun n y hn => (ag _ _ hn).trans (ag' _ _ hn).symm)
end IU13B2.Dyadic.InternalTree.Loom

-- Layer 13, SharpMarkedDefCompare.lean, lines 2–5.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel

-- Layer 13, SharpMarkedDefCompare.lean, lines 7–7.
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

-- Layer 13, SharpMarkedDefCompare.lean, lines 10–30.
theorem sharp_frame_rows_agree {U A R b : V.obj}
    (N J : SharpTruthFrame V U A) (h : SharpFrameMatch V N J R b)
    {c d a q : V.obj} (nc : V.mem c N.C) (jc : V.mem d J.C)
    (na : V.mem a N.E) (ja : V.mem q J.E) (rr : V.atPair R c d) (ag : sharpAssignmentAgree V b a q)
    (B : V.obj) : sharpFrameDefines N c a B ↔ sharpFrameDefines J d q B := by
  have point (x : V.obj) (xu : V.mem x U) :
      (∃ t, V.mem t N.E ∧ sharpAssignmentPush V a t x ∧ V.mem (V.ordered c t) N.S) ↔
      (∃ t, V.mem t J.E ∧ sharpAssignmentPush V q t x ∧ V.mem (V.ordered d t) J.S) := by
    obtain ⟨z,zn,zu⟩ := N.closure a x na xu
    obtain ⟨t,tj,tu⟩ := J.closure q x ja xu
    have pa := sharp_prefix_push (N.env _ na) (N.env _ zn) (J.env _ tj) h.normEn zu tu ag
    have matchTruth := sharp_paired_frame_truth N J h nc jc zn tj rr pa
    constructor
    · rintro ⟨s,sn,su,st⟩
      have e := sharp_assignment_push_unique (N.env _ na) (N.env _ sn) (N.env _ zn) su zu
      exact ⟨t,tj,tu,matchTruth.mp (e ▸ st)⟩
    · rintro ⟨s,sj,su,st⟩
      have e := sharp_assignment_push_unique (J.env _ ja) (J.env _ sj) (J.env _ tj) su tu
      exact ⟨z,zn,zu,matchTruth.mpr (e ▸ st)⟩
  exact ⟨fun g x => (g x).trans (and_congr_right fun xu => point x xu),
    fun g x => (g x).trans (and_congr_right fun xu => (point x xu).symm)⟩

end IU13B2.Dyadic.InternalTree.Loom

-- Layer 10, SharpActualCanonicalTermTickets.lean, lines 143–149.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A P : V.obj}


-- Layer 10, SharpActualCanonicalTermTickets.lean, lines 180–236.
theorem sharp_def_ticket_unique_value (T : SharpTruthFrame V U A)
    (syn : sharpLiteralSyntax V P T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy)
    {ticket X Y : V.obj} (hX : sharpDefTicketValue T ticket X) (hY : sharpDefTicketValue T ticket Y) :
    X = Y := by
  obtain ⟨b,C,i,R,r,e,k,a,rfl,rep,defX⟩ := hX
  obtain ⟨b',C',i',R',r',e',k',a',eq,rep',defY⟩ := hY
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_def_ticket_fields eq
  obtain ⟨d,D,j,S,s,eq,bw,_,ic,ae,_,ag,codes,read,bounds,_⟩ := rep
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_def_ticket_fields eq
  obtain ⟨d,D,j,S,s,eq,_,_,_,ae',_,ag',codes',read',_,_⟩ := rep'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_def_ticket_fields eq
  obtain ⟨Q,matchQ,rQ⟩ := sharp_same_frame_root_match T syn
    (fun u uc => ⟨codes u uc,codes' u uc⟩) bw
    (fun t u v uc => (read t u v uc).symm.trans (read' t u v uc))
    (fun t u v uc edge => (bounds t u v uc ((read t u v uc).mpr edge)).2)
  have agree : sharpAssignmentAgree V b a a' := fun j x h => (ag j x h).trans (ag' j x h).symm
  have yg := (sharp_frame_rows_agree T T matchQ (codes i ic) (codes' i ic) ae ae' (rQ i ic) agree X).mp defX
  exact V.laws.ext _ _ fun x => (yg x).trans (defY x).symm

theorem sharp_def_ticket_covers_row (T : SharpTruthFrame V U A)
    (syn : sharpLiteralSyntax V P T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy)
    {c a X : V.obj} (cc : V.mem c T.C) (ae : V.mem a T.E) (d : sharpFrameDefines T c a X) :
    ∃ ticket, sharpDefTicketValue T ticket X := by
  obtain ⟨e,k,i,C,b,r,ic,rfl,bw,cb,rm,ag,bounds,_⟩ := sharp_root_truth_finite_ticket T syn c a cc ae
  obtain ⟨Q,qp⟩ := V.cartesian (sharpTag V 8) C
  obtain ⟨R,rel⟩ := V.relate Q b (V.env e)
    (fun s => ∃ t j, s 0 = V.ordered t j ∧ sharpTagAt V (s 2) t j (s 1))
    (by
      apply D.some
      apply D.some
      apply D.both (D.orderedEq V 2 1 0)
      unfold sharpTagAt
      exact D.some ((D.atPair V 8 2 0).both (D.atPair V 0 1 4)))
  change V.Rel Q b R (fun p v => ∃ t j, p = V.ordered t j ∧ sharpTagAt V e t j v) at rel
  have read (t u v : V.obj) (uc : V.mem u C) :
      sharpDefTicketRows V R t u v ↔ sharpTagAt V e t u v := by
    constructor
    · intro h
      obtain ⟨x,y,yx,er⟩ := (rel.2 _ _ (emCompiler_sharp_rel_bound_cross rel h).1 (emCompiler_sharp_rel_bound_cross rel h).2).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) yx
      exact er
    · intro h
      have z := bounds _ _ _ uc h
      exact (rel.2 _ _ ((qp _).mpr ⟨_,_,z.1,uc,rfl⟩) z.2.1).mpr ⟨t,u,rfl,h⟩
  have codes (u : V.obj) (uc : V.mem u C) : V.mem (V.ordered (V.ordered e k) u) T.C := by
    obtain ⟨e',k',i',em,km,_,eq,ranks,grammar⟩ := (syn.2.1 _).mp cc
    obtain ⟨ek,ik⟩ := ordered_inj (M := V) eq
    obtain ⟨eqe,eqk⟩ := ordered_inj (M := V) ek
    subst e' k' i'
    exact (syn.2.1 _).mpr ⟨e,k,u,em,km,V.omega_ord.1 _ bw _ (cb _ uc),rfl,ranks,grammar⟩
  refine ⟨_,b,C,i,R,r,e,k,a,rfl,
    ⟨b,C,i,R,r,rfl,bw,cb,ic,ae,rm,ag,codes,read,
      (fun t u v uc hr => bounds _ _ _ uc ((read _ _ _ uc).mp hr)),?_⟩,d⟩
  intro q qR
  obtain ⟨key,v,keyQ,vb,eq⟩ := rel.1 q qR
  obtain ⟨t,u,tt,uc,rfl⟩ := (qp _).mp keyQ
  exact ⟨t,u,v,tt,uc,vb,eq⟩

end IU13B2.Dyadic.InternalTree.Loom
