import SharpMarkedInnerFrameRelations
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

def sharpBRankRel : SharpBoundedFormula :=
  .someMem 5 (.someMem 7 ((sharpBOrdered 3 1 0).and (sharpBAtPair 9 1 2)))

theorem sharp_inner_frame_rank (Z : SharpActualInnerZF V I)
    {D C E K : V.obj} (dc : I D) (cc : I C) (ec : I E) (kc : I K)
    (nodes : V.Product C E D) (rk : V.Map K C V.omega) :
    ∃ Rank, I Rank ∧ V.Map Rank D V.omega ∧ ∀ p c a,
      V.mem c C → V.mem a E → p = V.ordered c a → V.app Rank p = V.app K c := by
  let s := push C (push E (V.env K))
  have sc (n : Nat) : I (s n) := by rcases n with _|_|n; exact cc; exact ec; exact kc
  obtain ⟨R,rc,h⟩ := sharp_inner_relation Z dc (Z.ordinals _ V.omega_ord) s sc sharpBRankRel
  have rel : V.Rel D V.omega R (fun p n => ∃ c a, V.mem c C ∧ V.mem a E ∧
      p = V.ordered c a ∧ V.atPair K c n) := ⟨h.1,fun p n pd no => (h.2 p n pd no).trans (by
        unfold sharpBRankRel
        simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,sharp_bat_pair_sat]
        exact ⟨fun ⟨c,cc,a,ae,e,h⟩ => ⟨c,a,cc,ae,e,h⟩,fun ⟨c,a,cc,ae,e,h⟩ => ⟨c,cc,a,ae,e,h⟩⟩)⟩
  obtain ⟨m,rd⟩ := rel.map (fun p pd => by
    obtain ⟨c,a,cc,ae,rfl⟩ := (nodes p).mp pd
    refine ⟨_,(rk.2 _ cc).1,⟨c,a,cc,ae,rfl,(rk.2 _ cc).2⟩,?_⟩
    rintro n _ ⟨c',a',_,_,e,r⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (map_at rk r).symm)
  refine ⟨R,rc,m,fun p c a cc ae e => ?_⟩
  have pd := (nodes p).mpr ⟨c,a,cc,ae,e⟩
  obtain ⟨d,b,_,_,e',dr⟩ := rd _ pd
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans e')
  exact (map_at rk dr).symm

theorem sharp_actual_inner_truth_frame (Z : SharpActualInnerZF V I)
    (φ : Formula) (p q : V.obj) (code : ∀ x, φ.holds V.mem (push x (push p (V.env q))) ↔ I x)
    {U C K EqL EqR MemL MemR Mark Par Fl Fr Bdy : V.obj}
    (uc : I U) (cc : I C) (kc : I K) (el : I EqL) (er : I EqR) (ml : I MemL) (mr : I MemR)
    (mark : I Mark) (par : I Par) (fl : I Fl) (fr : I Fr) (bdy : I Bdy)
    (rk : V.Map K C V.omega)
    (bodyRange : ∀ c d, V.atPair Bdy c d → V.mem d C)
    (lower : ∀ c d, V.mem c C → V.mem d C →
      V.atPair Fl c d ∨ V.atPair Fr c d ∨ V.atPair Bdy c d →
      V.mem (V.app K d) (V.app K c)) :
    ∃ J : SharpTruthFrame V U Par,
      J.C = C ∧ J.EL = EqL ∧ J.ER = EqR ∧ J.ML = MemL ∧ J.MR = MemR ∧
      J.Mk = Mark ∧ J.Fl = Fl ∧ J.Fr = Fr ∧ J.Bdy = Bdy ∧
      I J.E ∧ I J.D ∧ I J.S ∧ ∀ a, V.mem a J.E ↔ I a ∧ V.Map a V.omega U := by
  obtain ⟨E,ec,eE⟩ := sharp_inner_map_space Z (Z.ordinals _ V.omega_ord) uc
  let env (a : V.obj) (ae : V.mem a E) := ((eE a).mp ae).2
  obtain ⟨D,dc,nodes⟩ := sharp_inner_product Z cc ec
  obtain ⟨Rank,rkc,rkm,rkr⟩ := sharp_inner_frame_rank Z dc cc ec kc nodes rk
  obtain ⟨A,ac,atomic⟩ := sharp_inner_atomic_graph Z dc cc ec uc el er ml mr mark par nodes env
  obtain ⟨L,lc,lr⟩ := sharp_inner_binary_rel Z dc cc ec fl nodes
  obtain ⟨R,rc,rr⟩ := sharp_inner_binary_rel Z dc cc ec fr nodes
  obtain ⟨H,hc,hr⟩ := sharp_inner_body_rel Z dc cc ec bdy uc nodes env
  obtain ⟨Q,qc,qr⟩ := sharp_inner_quantifier_mask Z dc cc ec bdy nodes bodyRange
  have low (i j c d a b : V.obj) (id : V.mem i D) (jd : V.mem j D)
      (e : i = V.ordered c a) (e' : j = V.ordered d b)
      (h : V.atPair Fl c d ∨ V.atPair Fr c d ∨ V.atPair Bdy c d) :
      V.mem j D ∧ V.mem (V.app Rank j) (V.app Rank i) := by
    obtain ⟨c',a',c'c,a'e,iE⟩ := (nodes i).mp id
    obtain ⟨d',b',d'c,b'e,jE⟩ := (nodes j).mp jd
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans iE)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e'.symm.trans jE)
    exact ⟨jd,(rkr j d b d'c b'e e').symm ▸ (rkr i c a c'c a'e e).symm ▸ lower c d c'c d'c h⟩
  have children : sharpChildren V D Rank L R H := by
    intro i j id ed
    rcases ed with h|h|h
    · have jd := (sharp_rel_bound lr _ _ h).2
      obtain ⟨c,d,a,eq,eq',e⟩ := (lr.2 _ _ id jd).mp h
      exact low i j c d a a id jd eq eq' (.inl e)
    · have jd := (sharp_rel_bound rr _ _ h).2
      obtain ⟨c,d,a,eq,eq',e⟩ := (rr.2 _ _ id jd).mp h
      exact low i j c d a a id jd eq eq' (.inr (.inl e))
    · have jd := (sharp_rel_bound hr _ _ h).2
      obtain ⟨c,d,a,b,_,eq,eq',e,_,_⟩ := (hr.2 _ _ id jd).mp h
      exact low i j c d a b id jd eq eq' (.inr (.inr e))
  obtain ⟨S,sc,sr⟩ := sharp_inner_original_tarski Z φ p q code dc ac lc rc qc hc rkc rkm children
  let J : SharpTruthFrame V U Par :=
    ⟨C,E,D,Rank,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,A,L,R,Q,H,S,nodes,env,
      fun a x ae xu => by
        obtain ⟨b,bc,bm,up⟩ := sharp_inner_push_assignment Z uc ((eE a).mp ae).1 xu (env a ae)
        exact ⟨b,(eE b).mpr ⟨bc,bm⟩,up⟩,rkm,children,atomic,qr,lr,rr,hr.2,sr⟩
  exact ⟨J,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ec,dc,sc,eE⟩

end IU13B2.Dyadic.InternalTree.Loom
