import SharpActualEMSliceTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V} {B K W C E S D F T L c a : V.obj}

/-- A disagreement in any internally closed fragment occurs already at
a quantifier true on K and false on W. The failed instance in W uses
a new object, and every old instance agrees and is true. -/
theorem sharp_actual_em_slice_localize (G : SharpEMDecoder V)
    (small : sharpEMTicketFrame V B K C E S) (big : sharpEMTicketFrame V B W D F T)
    (sub : V.sub K W) (lc : V.sub L C)
    (down : ∀ p d, V.mem p L → V.mem d C →
      V.atPair G.Fl p d ∨ V.atPair G.Fr p d ∨ V.atPair G.Bdy p d → V.mem d L)
    (cl : V.mem c L) (ae : V.mem a E) (diff : ¬ (V.atPair S c a ↔ V.atPair T c a)) :
    ∃ p g d x, V.mem p L ∧ V.mem g E ∧ V.atPair S p g ∧ ¬ V.atPair T p g ∧
      V.mem d L ∧ V.atPair G.Bdy p d ∧ V.mem x W ∧ ¬ V.mem x K ∧
      ¬ sharpEMInst V W T d g x ∧
      ∀ y, V.mem y K → sharpEMInst V K S d g y ∧ sharpEMInst V W T d g y := by
  obtain ⟨hc,_,_,_,_,sk⟩ := sharp_actual_em_slice_reader G small
  obtain ⟨_,_,_,_,_,sw⟩ := sharp_actual_em_slice_reader G big
  subst C
  let env := push G.K (push L (push E (push S (V.env T))))
  obtain ⟨Bad,bad⟩ := V.cut V.omega env (fun s => ∃ p g, V.atPair (s 1) p (s 0) ∧
    V.mem p (s 2) ∧ V.mem g (s 3) ∧ ¬ (V.atPair (s 4) p g ↔ V.atPair (s 5) p g))
    (by int16410)
  change ∀ i, V.mem i Bad ↔ V.mem i V.omega ∧ ∃ p g, V.atPair G.K p i ∧
    V.mem p L ∧ V.mem g E ∧ ¬ (V.atPair S p g ↔ V.atPair T p g) at bad
  have k := G.rank.2 _ (lc _ cl)
  have b := (bad _).mpr ⟨k.1,c,a,k.2,cl,ae,diff⟩
  obtain ⟨i,ib,least⟩ := V.laws.foundation Bad (nonempty_set b)
  obtain ⟨_,p,g,pi,pl,ge,fail⟩ := (bad _).mp ib
  have pc := lc _ pl
  have gm := (sk.env _).mp ge
  have gw := sharp_em_map_widen gm sub
  have near (d b : V.obj) (dc : V.mem d G.C)
      (edge : V.atPair G.Fl p d ∨ V.atPair G.Fr p d ∨ V.atPair G.Bdy p d)
      (bm : V.Map b V.omega K) : V.atPair S d b ↔ V.atPair T d b := by
    apply Classical.byContradiction
    intro nd
    have di := G.decrease _ _ pc dc edge
    rw [map_at G.rank pi] at di
    have dk := G.rank.2 d dc
    exact least _ di ((bad _).mpr ⟨dk.1,d,b,dk.2,down _ _ pl dc edge,(sk.env _).mpr bm,nd⟩)
  have inst (d y : V.obj) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d) (yk : V.mem y K) :
      sharpEMInst V K S d g y ↔ sharpEMInst V W T d g y := by
    obtain ⟨b,bm,pushb⟩ := sharp_assignment_push_exists yk gm
    have bw := sharp_em_map_widen bm sub
    have same := near _ _ dc (.inr (.inr pd)) bm
    constructor
    · rintro ⟨u,um,pushu,yes⟩
      exact ⟨b,bw,pushb,same.mp (sharp_assignment_push_unique gm um bm pushu pushb ▸ yes)⟩
    · rintro ⟨u,um,pushu,yes⟩
      exact ⟨b,bm,pushb,same.mpr (sharp_assignment_push_unique gw um bw pushu pushb ▸ yes)⟩
  have le : V.atPair T p g → V.atPair S p g := by
    intro ht
    apply (sk.step _ _ pc gm).mpr
    rcases (sw.step _ _ pc gw).mp ht with atom|⟨d,e,dc,ec,l,r,imp⟩|⟨tag,all⟩
    · exact .inl atom
    · exact .inr (.inl ⟨d,e,dc,ec,l,r,(imp_congr (near _ _ dc (.inl l) gm)
        (near _ _ ec (.inr (.inl r)) gm)).mpr imp⟩)
    · exact .inr (.inr ⟨tag,fun d y dc pd yk =>
        (inst _ _ dc pd yk).mpr (all _ _ dc pd (sub _ yk))⟩)
  have no : ¬ V.atPair T p g := fun ht => fail ⟨fun _ => ht,le⟩
  have yes : V.atPair S p g := Classical.byContradiction fun n =>
    fail ⟨fun h => (n h).elim,le⟩
  have notClause := fun h => no ((sw.step _ _ pc gw).mpr h)
  rcases (sk.step _ _ pc gm).mp yes with atom|⟨d,e,dc,ec,l,r,imp⟩|⟨tag,all⟩
  · exact (notClause (.inl atom)).elim
  · exact (notClause (.inr (.inl ⟨d,e,dc,ec,l,r,(imp_congr (near _ _ dc (.inl l) gm)
      (near _ _ ec (.inr (.inl r)) gm)).mp imp⟩))).elim
  · apply Classical.byContradiction
    intro none
    apply notClause
    refine .inr (.inr ⟨tag,?_⟩)
    intro d x dc pd xw
    have old (y : V.obj) (yk : V.mem y K) :=
      And.intro (all _ _ dc pd yk) ((inst _ _ dc pd yk).mp (all _ _ dc pd yk))
    apply Classical.byContradiction
    intro nx
    exact none ⟨p,g,d,x,pl,ge,yes,no,down _ _ pl dc (.inr (.inr pd)),pd,xw,
      fun xk => nx (old _ xk).2,nx,old⟩

/-- In the full language a disagreement produces an actual failed
assignment outside the smaller stock and no failed instance in K. -/
theorem sharp_actual_em_slice_counterexample (G : SharpEMDecoder V)
    (small : sharpEMTicketFrame V B K C E S) (big : sharpEMTicketFrame V B W D F T)
    (sub : V.sub K W) (cc : V.mem c C) (ae : V.mem a E)
    (diff : ¬ (V.atPair S c a ↔ V.atPair T c a)) :
    ∃ p g d x b, V.mem p G.C ∧ V.mem g E ∧ V.atPair S p g ∧ ¬ V.atPair T p g ∧
      V.mem d G.C ∧ V.atPair G.Bdy p d ∧ V.mem x W ∧ ¬ V.mem x K ∧
      V.mem b F ∧ ¬ V.mem b E ∧ sharpAssignmentPush V g b x ∧ ¬ V.atPair T d b ∧
      ¬ sharpEMInst V W T d g x ∧
      ∀ y, V.mem y K → sharpEMInst V K S d g y ∧ sharpEMInst V W T d g y := by
  obtain ⟨p,g,d,x,pc,ge,yes,no,dc,pd,xw,nk,nx,old⟩ :=
    sharp_actual_em_slice_localize G small big sub (L := C) (fun _ h => h)
      (fun _ _ _ h _ => h) cc ae diff
  obtain ⟨hc,_,_,_,_,sk⟩ := sharp_actual_em_slice_reader G small
  obtain ⟨_,_,_,_,_,sw⟩ := sharp_actual_em_slice_reader G big
  have gw := sharp_em_map_widen ((sk.env _).mp ge) sub
  obtain ⟨b,bm,gb⟩ := sharp_assignment_push_exists xw gw
  exact ⟨p,g,d,x,b,hc ▸ pc,ge,yes,no,hc ▸ dc,pd,xw,nk,(sw.env _).mpr bm,
    fun be => nk (pair_domain ((sk.env _).mp be) gb.1).2,gb,
    fun db => nx ⟨b,bm,gb,db⟩,nx,old⟩

/-- For an internally quantifier-free code no reflection hypothesis is
needed, including when its internal rank is nonstandard. -/
theorem sharp_actual_em_slice_no_quantifier
    (small : sharpEMTicketFrame V B K C E S) (big : sharpEMTicketFrame V B W D F T)
    (sub : V.sub K W)
    (qf : sharpEMNoQuantifier V C G.Fl G.Fr G.Bdy c) (ae : V.mem a E) :
    V.atPair S c a ↔ V.atPair T c a := by
  obtain ⟨L,lc,cl,closed⟩ := qf
  have down (p d : V.obj) (pl : V.mem p L) (_ : V.mem d C)
      (edge : V.atPair G.Fl p d ∨ V.atPair G.Fr p d ∨ V.atPair G.Bdy p d) : V.mem d L := by
    rcases edge with l|r|bd
    · exact (closed _ pl).1 _ (.inl l)
    · exact (closed _ pl).1 _ (.inr r)
    · exact ((closed _ pl).2 _ bd).elim
  apply Classical.byContradiction
  intro diff
  obtain ⟨p,_,d,_,pl,_,_,_,_,pd,_⟩ := sharp_actual_em_slice_localize G small big sub lc down cl ae diff
  exact (closed _ pl).2 d pd

end IU13B2.Dyadic.InternalTree.Loom
