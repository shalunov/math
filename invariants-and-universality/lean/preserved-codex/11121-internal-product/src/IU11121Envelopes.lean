import IU11121OpenAdd
/-! Strict rational upper approximation by a coded open event.
Choice of approximants for a sequence is an actual ground function. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

theorem upper_approx (alg : Algebra V j x b) (l : Ledger V j x c f) (ext : ExtensionMap V b c f g)
    (ha : V.mem a b) (pq : PosRat V.toSets q) (pr : PosRat V.toSets r)
    (lt : RatLT V.toSets q r) (bound : ¬ V.mem q (V.app g a)) :
    ∃ d, V.mem d b ∧ Opens V c d ∧ V.sub a d ∧ ¬ V.mem r (V.app g d) := by
  have no : ¬ Above V c f a r := fun ab => bound ((ext.2 a ha _).mpr ⟨pq,r,pr,lt,ab⟩)
  obtain ⟨p,h⟩ := not_forall.mp no
  obtain ⟨⟨m,inc,cov⟩,neg⟩ := not_imp.mp h
  have mb : V.Map p V.omega b :=
    ⟨m.1,fun n hn => ⟨(field_gen alg l.1).2.1 _ (m.2 _ hn).1,(m.2 _ hn).2⟩⟩
  obtain ⟨d,db,un⟩ := union_event (V := V) alg.2.1 mb
  exact ⟨d,db,⟨p,m,inc,un⟩,fun z hz => (un _).mpr (cov _ hz),
    fun k => neg ((open_cost alg.1 l (ext.2 d db) m inc un r).mp k)⟩

def SimpleOpen (V : ZFCModel.{0}) (c d : V.obj) :=
  ∃ p, V.Map p V.omega c ∧ Chain V p ∧ CodedUnion V V.omega p d

theorem simple_open : SimpleOpen V c d ↔ Opens V c d := by
  refine exists_congr fun _ => and_congr_right fun m =>
    and_congr (chain_iff (V := V) m) (union_iff (V := V) m)

theorem dOpen (V : ZFCModel.{0}) (c d : Nat) :
    V.D (fun s => SimpleOpen V (s c) (s d)) := by
  unfold SimpleOpen Chain CodedUnion
  apply D.some
  apply D.both (Extension.liftgraph (Extension.tIndex V 0) (Extension.tOmega V) (Extension.tIndex V (c+1)))
  treeCode V

theorem family_opens (alg : Algebra V j x b) (cl : FieldOf V j x c) :
    ∃ u, V.sub u b ∧ ∀ d, V.mem d u ↔ Opens V c d := by
  obtain ⟨u,h⟩ := V.cut b (V.env c) (fun z => SimpleOpen V (z 1) (z 0)) (dOpen V 1 0)
  exact ⟨u,fun _ m => ((h _).mp m).1,fun d => (h _).trans
    ((and_congr Iff.rfl (simple_open (V := V))).trans (and_iff_right_of_imp (opens_event alg cl)))⟩

theorem simultaneous_approx {z : V.obj} (alg : Algebra V j x b)
    (l : Ledger V j x c f) (ext : ExtensionMap V b c f g)
    (m : V.Map p V.omega b) (mr : V.Map r V.omega z)
    (bounds : ∀ i, V.mem i V.omega → ∃ q, PosRat V.toSets q ∧ PosRat V.toSets (V.app r i) ∧
      RatLT V.toSets q (V.app r i) ∧ ¬ V.mem q (V.app g (V.app p i))) :
    ∃ w, V.Map w V.omega b ∧ (∀ i, V.mem i V.omega → Opens V c (V.app w i) ∧
      V.sub (V.app p i) (V.app w i) ∧ ¬ V.mem (V.app r i) (V.app g (V.app w i))) ∧
      ∃ v, ArrayOf V v c ∧ ∀ i, V.mem i V.omega →
        Inc V.toSets (V.app v i) ∧ UnionSeq V.toSets (V.app v i) (V.app w i) := by
  obtain ⟨u,ub,op⟩ := family_opens alg l.1
  obtain ⟨t,mg⟩ := ext.1
  obtain ⟨R,h⟩ := V.relate V.omega u (push p (push r (V.env g)))
    (fun z => ∃ a s y, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) (z 0) s ∧
      V.atPair (z 4) (z 1) y ∧ V.sub a (z 1) ∧ ¬ V.mem s y) (by int16410)
  obtain ⟨w,mw,sel⟩ := select h (by
    intro i hi
    obtain ⟨q,pq,pr,lt,bound⟩ := bounds _ hi
    obtain ⟨d,db,od,sub,neg⟩ := upper_approx alg l ext (m.2 _ hi).1 pq pr lt bound
    exact ⟨d,(op d).mpr od,_,_,_,(m.2 _ hi).2,(mr.2 _ hi).2,(mg.2 d db).2,sub,neg⟩)
  have all (i) (hi : V.mem i V.omega) := (op _).mp (mw.2 _ hi).1
  have wb : V.Map w V.omega b := ⟨mw.1,fun i hi => ⟨ub _ (mw.2 i hi).1,(mw.2 i hi).2⟩⟩
  refine ⟨w,wb,?_,gather_opens (V := V) wb all⟩
  intro i hi
  obtain ⟨a,s,y,pa,rs,gy,sub,neg⟩ := sel _ hi
  change V.atPair p i a at pa
  change V.atPair r i s at rs
  change V.atPair g (V.app w i) y at gy
  rw [map_at m pa,map_at mr rs,map_at mg gy]
  exact ⟨all i hi,sub,neg⟩

end
end IU11121.ProductSpace

