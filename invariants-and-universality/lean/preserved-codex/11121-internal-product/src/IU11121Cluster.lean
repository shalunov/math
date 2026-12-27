import IU11121FiniteInduction
/-! An internal ultrafilter chooses one bit at each coordinate. The
resulting map agrees with a filter member on every internal finite set. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def Local (V : ZFCModel.{0}) (j x a : V.obj) :=
  V.sub a x ∧ ∃ u, FiniteSubset V.toSets u j ∧ Extension.Controls V x a u

theorem bit_set (sp : Space V j x) (ij : V.mem i j) (v : V.obj) :
    ∃ e, Forcing.BitEvent V.toSets x i v e := by
  obtain ⟨e,h⟩ := V.cut x (push i (V.env v))
    (fun z => V.atPair (z 0) (z 1) (z 2)) (by int16410)
  refine ⟨e,fun r => (h _).trans (and_congr_right fun hr => ?_)⟩
  have m := (sp _).mp hr
  exact ⟨map_at m,fun e => e ▸ (m.2 _ ij).2⟩

theorem point (sp : Space V j x) (pf : Ultra V x g) :
    ∃ r, V.mem r x ∧ ∀ i, V.mem i j → ∃ d, V.mem d g ∧
      ∀ t, V.mem t d → V.app t i = V.app r i := by
  obtain ⟨R,h⟩ := V.relate j V.two (V.env g)
    (fun z => ∃ a, V.mem a (z 2) ∧ ∀ t, V.mem t a → V.atPair t (z 0) (z 1)) (by int16410)
  obtain ⟨r,m,sel⟩ := select h (by
    intro i hi
    obtain ⟨d,hd⟩ := bit_set sp hi V.empty
    obtain ⟨e,he⟩ := bit_set sp hi V.one
    have covers (w) (wx : V.mem w x) : V.mem w d ∨ V.mem w e :=
      ((Forcing.two_iff V.laws _).mp (((sp w).mp wx).2 _ hi).1).elim
        (fun eq => .inl ((hd _).mpr ⟨wx,eq⟩)) (fun eq => .inr ((he _).mpr ⟨wx,eq⟩))
    have row {u v} (c : Forcing.BitEvent V.toSets x i v u) (a) (m : V.mem a u) :
        V.atPair a i v := by
      obtain ⟨ax,e⟩ := (c _).mp m
      exact e ▸ (((sp _).mp ax).2 i hi).2
    rcases ultra_split pf (fun w m => ((hd _).mp m).1)
        (fun w m => ((he _).mp m).1) covers with dg|eg
    · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),d,dg,row hd⟩
    · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inr rfl),e,eg,row he⟩)
  refine ⟨r,(sp _).mpr m,?_⟩
  intro i hi
  obtain ⟨a,ag,c⟩ := sel _ hi
  exact ⟨a,ag,fun t ht => map_at ((sp _).mp ((pf.1.2.1 a ag).1 t ht)) (c t ht)⟩

theorem finite_test (sp : Space V j x) (pf : Proper V x g) (rx : V.mem r x)
    (sel : ∀ i, V.mem i j → ∃ d, V.mem d g ∧ ∀ t, V.mem t d → V.app t i = V.app r i)
    (fin : FiniteSubset V.toSets u j) :
    ∃ d, V.mem d g ∧ ∀ t, V.mem t d → ∀ i, V.mem i u → V.app t i = V.app r i := by
  obtain ⟨B,h⟩ := V.cut (V.power j) (push g (V.env r))
    (fun z => ∃ d, V.mem d (z 1) ∧ ∀ t, V.mem t d → ∀ i, V.mem i (z 0) →
       ∃ v, V.atPair t i v ∧ V.atPair (z 2) i v) (by int16410)
  have read (s) : V.mem s B ↔ V.sub s j ∧
      ∃ d, V.mem d g ∧ ∀ t, V.mem t d → ∀ i, V.mem i s → V.app t i = V.app r i := by
    apply (h s).trans
    constructor
    · rintro ⟨a,d,m,c⟩
      refine ⟨(V.laws.power_spec _ _).mp a,d,m,?_⟩
      intro t ht i hi
      obtain ⟨v,p,q⟩ := c t ht i hi
      exact (map_at ((sp _).mp ((pf.2.1 _ m).1 _ ht)) p).trans (map_at ((sp _).mp rx) q).symm
    · rintro ⟨sj,d,m,c⟩
      refine ⟨(V.laws.power_spec _ _).mpr sj,d,m,?_⟩
      intro t ht i hi
      have tx := (pf.2.1 _ m).1 _ ht
      exact ⟨_,(((sp _).mp tx).2 i (sj i hi)).2,(c t ht i hi).symm ▸
        (((sp _).mp rx).2 i (sj i hi)).2⟩
  suffices p : V.mem u B from ((read _).mp p).2
  refine finite_induction (V := V) B ((read _).mpr ⟨(finite_zero V j).1,x,pf.1,
    fun _ _ i hi => (V.laws.empty_spec i hi).elim⟩) ?_ fin
  intro t i _ ij _ ht
  obtain ⟨tj,d,dg,dc⟩ := (read _).mp ht
  obtain ⟨e,eg,ec⟩ := sel _ ij
  obtain ⟨w,k⟩ := Forcing.intersection V.laws d e
  have wg := pf.2.2 _ _ w dg eg (fun z l => (pf.2.1 _ dg).1 _ ((k z).mp l).1)
    (fun z l r => (k z).mpr ⟨l,r⟩)
  refine (read _).mpr ⟨fun z hz => ((V.adjoin_iff _ _ _).mp hz).elim (tj z)
      (fun a => a.symm ▸ ij),w,wg,?_⟩
  intro z hz a ha
  obtain ⟨zd,ze⟩ := (k _).mp hz
  rcases (V.adjoin_iff _ _ _).mp ha with h|rfl
  · exact dc z zd a h
  · exact ec z ze

theorem cluster (sp : Space V j x) (pf : Ultra V x g) :
    ∃ r, V.mem r x ∧ ∀ a, Local V j x a → (V.mem a g ↔ V.mem r a) := by
  obtain ⟨r,rx,sel⟩ := point sp pf
  refine ⟨r,rx,?_⟩
  rintro a ⟨ax,u,fin,c⟩
  obtain ⟨d,dg,same⟩ := finite_test sp pf.1 rx sel fin
  have law (z) (zd : V.mem z d) : V.mem z a ↔ V.mem r a := by
    have zx := (pf.1.2.1 _ dg).1 _ zd
    apply c _ _ zx rx
    intro i v hi
    have eq := same z zd i hi
    have mz := (sp _).mp zx
    have mr := (sp _).mp rx
    exact ⟨fun e => (eq.symm.trans (map_at mz e)) ▸ (mr.2 _ (fin.1 _ hi)).2,
      fun e => (eq.trans (map_at mr e)) ▸ (mz.2 _ (fin.1 _ hi)).2⟩
  constructor
  · intro ag
    obtain ⟨w,t⟩ := Forcing.intersection V.laws d a
    have wg := pf.1.2.2 _ _ w dg ag (fun z l => ax _ ((t z).mp l).2)
      (fun z l r => (t z).mpr ⟨l,r⟩)
    obtain ⟨z,hz⟩ := (pf.1.2.1 _ wg).2
    exact (law _ ((t z).mp hz).1).mp ((t z).mp hz).2
  · exact fun ra => inherited pf.1 dg ax (fun z h => (law z h).mpr ra)

end IU11121.ProductSpace
