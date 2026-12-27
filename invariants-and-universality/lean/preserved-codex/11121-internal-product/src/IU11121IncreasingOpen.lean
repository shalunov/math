import IU11121Diagonal
/-! Here 'open' always means an internal increasing countable union
of finite-coordinate events, not an arbitrary union of cylinders. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def Opens (V : ZFCModel.{0}) (c a : V.obj) :=
  ∃ p, V.Map p V.omega c ∧ Inc V.toSets p ∧ UnionSeq V.toSets p a

theorem opens_basic (ha : V.mem a c) : Opens V c a := by
  obtain ⟨p,⟨m,inc,cov⟩,eq⟩ := constant_cover (V := V) ha (show V.sub a a from fun _ h => h)
  exact ⟨p,m,inc,fun r => ⟨cov r,fun ⟨_,hn,k⟩ => eq _ hn ▸ k⟩⟩

theorem opens_event (alg : Algebra V j x b) (cl : FieldOf V j x c) (op : Opens V c a) :
    V.mem a b := by
  obtain ⟨p,m,_,un⟩ := op
  exact alg.2.1.2.2.2 p a ⟨m.1,fun n hn => ⟨(field_gen alg cl).2.1 _ (m.2 n hn).1,(m.2 n hn).2⟩⟩ un

theorem gather_opens (m : V.Map p V.omega b) (op : ∀ i, V.mem i V.omega → Opens V c (V.app p i)) :
    ∃ w, ArrayOf V w c ∧ ∀ i, V.mem i V.omega →
      Inc V.toSets (V.app w i) ∧ UnionSeq V.toSets (V.app w i) (V.app p i) := by
  obtain ⟨d,hd⟩ := V.map_space V.omega c
  obtain ⟨r,hr⟩ := V.relate V.omega d (push p (V.env V.omega))
    (fun z => Chain V (z 1) ∧ ∃ a, V.atPair (z 2) (z 0) a ∧ CodedUnion V (z 3) (z 1) a)
    (by unfold Chain CodedUnion; treeCode V)
  obtain ⟨w,mw,sel⟩ := select hr (by
    intro i hi
    obtain ⟨l,ml,il,un⟩ := op i hi
    exact ⟨l,(hd _).mpr ml,(chain_iff (V := V) ml).mpr il,_,(m.2 _ hi).2,(union_iff (V := V) ml).mpr un⟩)
  have ar : ArrayOf V w c := ⟨⟨_,mw⟩,fun i hi => (hd _).mp (mw.2 _ hi).1⟩
  refine ⟨w,ar,?_⟩
  intro i hi
  obtain ⟨ch,a,pa,un⟩ := sel i hi
  change V.atPair p i a at pa
  rw [map_at m pa]
  exact ⟨(chain_iff (V := V) (ar.2 _ hi)).mp ch,(union_iff (V := V) (ar.2 _ hi)).mp un⟩

theorem opens_unions (cl : FieldOf V j x c) (m : V.Map p V.omega b)
    (op : ∀ i, V.mem i V.omega → Opens V c (V.app p i)) (un : UnionSeq V.toSets p a) :
    Opens V c a := by
  obtain ⟨w,ar,h⟩ := gather_opens (V := V) m op
  obtain ⟨g,mg,inc,read⟩ := diagonal cl ar (fun i hi => (h i hi).1)
  refine ⟨g,mg,inc,fun r => (un r).trans ?_⟩
  constructor
  · rintro ⟨i,hi,ri⟩
    obtain ⟨n,hn,rn⟩ := ((h _ hi).2 _).mp ri
    obtain ⟨k,hk,ik,nk⟩ := bound_two (V := V) hi hn
    exact ⟨k,hk,(read _ hk _).mpr ⟨i,ik,lift_inc (V := V) (ar.2 _ hi) (h i hi).1 hk nk r rn⟩⟩
  · rintro ⟨n,hn,rn⟩
    obtain ⟨i,ik,ri⟩ := (read _ hn _).mp rn
    have hi := V.omega_ord.1 _ (V.laws.infinity.1.2 _ hn) _ ik
    exact ⟨i,hi,((h _ hi).2 _).mpr ⟨n,hn,ri⟩⟩

theorem open_cost (sp : Space V j x) (l : Ledger V j x c f) (out : Outer V c f a t)
    (m : V.Map p V.omega c) (inc : Inc V.toSets p) (un : UnionSeq V.toSets p a) (q : V.obj) :
    V.mem q t ↔ Exceeds V f p q := by
  refine ⟨under l out ⟨m,inc,fun _ => (un _).mp⟩,?_⟩
  rintro ⟨i,hi,h⟩
  have ha := (m.2 _ hi).1
  have cut := score_cut (l.2.2 _ ha)
  obtain ⟨pq,r,hr,lt⟩ := cut.2.1 _ h
  refine (out _).mpr ⟨pq,r,(cut.2.1 _ hr).1,lt,?_⟩
  rintro g ⟨mg,ig,cov⟩
  obtain ⟨n,hn,all⟩ := compact sp ((l.1 _).mp ha) mg (fun k hk => (l.1 _).mp (mg.2 _ hk).1)
    (fun z m => cov z ((un _).mpr ⟨_,hi,m⟩))
  have sub : V.sub (V.app p i) (V.app g n) := by
    intro z hz
    obtain ⟨k,hk,hz⟩ := all z hz
    exact inc_all (V := V) mg ig hn hk z hz
  exact ⟨n,hn,score_mono sp l ha (mg.2 _ hn).1 sub _ hr⟩

theorem opens_continuity (alg : Algebra V j x b) (l : Ledger V j x c f) (ext : ExtensionMap V b c f g)
    (m : V.Map p V.omega b) (inc : Inc V.toSets p) (un : UnionSeq V.toSets p a)
    (op : ∀ i, V.mem i V.omega → Opens V c (V.app p i)) (q : V.obj) :
    V.mem q (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app g (V.app p n)) := by
  have out := ext.2 _ (alg.2.1.2.2.2 _ _ m un)
  constructor
  · intro h
    obtain ⟨w,ar,cov⟩ := gather_opens (V := V) m op
    obtain ⟨z,mz,iz,read⟩ := diagonal l.1 ar (fun i hi => (cov i hi).1)
    have cover (r) (ra : V.mem r a) : ∃ d, V.mem d V.omega ∧ V.mem r (V.app z d) := by
      obtain ⟨i,hi,ri⟩ := (un r).mp ra
      obtain ⟨d,hd,rd⟩ := ((cov _ hi).2 _).mp ri
      obtain ⟨v,hv,iv,dv⟩ := bound_two (V := V) hi hd
      exact ⟨v,hv,(read _ hv _).mpr ⟨i,iv,lift_inc (V := V) (ar.2 _ hi) (cov i hi).1 hv dv r rd⟩⟩
    obtain ⟨i,hi,qi⟩ := under l out ⟨mz,iz,cover⟩ h
    have sub : V.sub (V.app z i) (V.app p i) := by
      intro r hr
      obtain ⟨d,di,rd⟩ := (read _ hi _).mp hr
      have hd := V.omega_ord.1 _ (V.laws.infinity.1.2 _ hi) _ di
      exact lift_inc (V := V) m inc hi di r (((cov _ hd).2 _).mpr ⟨_,hi,rd⟩)
    have zo := ext.2 _ ((field_gen alg l.1).2.1 _ (mz.2 _ hi).1)
    refine ⟨i,hi,outer_mono zo (ext.2 _ (m.2 _ hi).1) sub q ?_⟩
    rwa [outer_extends alg.1 l (mz.2 _ hi).1 zo]
  · rintro ⟨i,hi,h⟩
    exact outer_mono (ext.2 _ (m.2 _ hi).1) out (fun r hr => (un _).mpr ⟨_,hi,hr⟩) _ h

end
end IU11121.ProductSpace

