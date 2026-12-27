import CrossJoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {p b x y : M.obj} (g : Generic (first M) G) {Y : Set (Ext g).obj}

include g in
theorem meet_first_slice (P : Presentation (tripleOrder A)) (d : DenseOn M P.carrier P.edges D)
    (ha : M.mem a A.Q) :
    ∃ p ∈ G, ∃ v, M.atPair D p v ∧ Edge M M.omega (C M) p (M.ordered v a) := by
  obtain ⟨E,e⟩ := M.cut (pres M).carrier (push D (push a (M.env P.edges)))
    (fun s => ∃ v r z t, M.atPair (s 1) (s 0) v ∧ z = M.ordered (s 0) v ∧
      t = M.ordered r (s 2) ∧ M.atPair (s 3) z t) (by int16410)
  change ∀ p, M.mem p E ↔ M.mem p (pres M).carrier ∧
    ∃ v r z t, M.atPair D p v ∧ z = M.ordered p v ∧
      t = M.ordered r a ∧ M.atPair P.edges z t at e
  have dense : FirstTrace.DenseIn M (pres M).carrier E := by
    refine ⟨fun _ u => ((e _).mp u).1,?_⟩
    intro x hx
    obtain ⟨s,J,h,rfl⟩ := split_stock A ha
    obtain ⟨u,w⟩ := (A.handsets _).mp h.2.1
    obtain ⟨r,hr,l,_⟩ := extend_many (((pres M).valid _).mp hx) u (finite_count w) (zero_real M)
    have t := (triple_iff _ _ _ _).mpr ⟨hr.1,h,l⟩
    obtain ⟨z,hz,k⟩ := d.2 _ ((P.valid _).mpr t)
    obtain ⟨p,v,hp,_,_,rfl⟩ := (P.valid _).mp (d.1 _ hz)
    have f := ((step_simple _ _ _ _ _).mp ((P.edge _ _).mp k).2.2).1
    exact ⟨p,(e p).mpr ⟨((pres M).valid _).mpr hp,v,r,_,_,hz,rfl,rfl,k⟩,
      fun _ b => f _ (hr.2.2 _ b)⟩
  obtain ⟨p,hp,v⟩ := FirstTrace.Generic_meet g E dense
  obtain ⟨b,r,_,_,l,rfl,rfl,k⟩ := ((e _).mp v).2
  exact ⟨_,hp,b,l,((step_simple _ _ _ _ _).mp ((P.edge _ _).mp k).2.2).2⟩

theorem meet_joint (k : Generic (successor A g) Y) (P : Presentation (tripleOrder A))
    (d : DenseOn M P.carrier P.edges D) : ∃ z, M.mem z D ∧ z ∈ joint A g Y := by
  obtain ⟨N,name⟩ := edge_name A
  let T := secondPresentation A name g
  let W := Ext g
  let e := emb g
  obtain ⟨E,b⟩ := W.cut T.carrier (push (gen g) (W.env (e.j D)))
    (fun s => ∃ p, W.mem p (s 1) ∧ W.atPair (s 2) p (s 0)) (by int16410)
  have dense : DenseOn W T.carrier T.edges E := by
    refine ⟨fun _ l => ((b _).mp l).1,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (e.members A.Q _).mp hx
    obtain ⟨p,hp,v,hv,j⟩ := meet_first_slice g P d ha
    have m := (triple_simple.mp ((P.valid _).mp (d.1 _ hv))).2.1
    have l := (e.mem _ _).mpr m
    exact ⟨_,(b _).mpr ⟨l,_,(in_filter (pres M) g _).mpr hp,(e.graph _ _ _).mpr hv⟩,
      (T.edge _ _).mpr ⟨l,hx,(compare_at A g m ha).mpr ⟨p,hp,j⟩⟩⟩
  obtain ⟨z,hz,f⟩ := (to_meets T k).meets _ dense
  obtain ⟨v,_,rfl⟩ := (e.members A.Q _).mp ((b _).mp hz).1
  obtain ⟨p,hp,r⟩ := ((b _).mp hz).2
  obtain ⟨u,hu,rfl⟩ := (filter_mem (pres M) g p).mp hp
  have t := (e.graph _ _ _).mp r
  exact ⟨_,t,(P.valid _).mp (d.1 _ t),_,_,rfl,hu,f⟩

end IU13B2.Dyadic.Cross
