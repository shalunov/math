import IU11121Generated
/-! Internal assignments, restrictions and extension by zero. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
theorem smaller_domain (fin : FiniteSubset V.toSets u j) (sub : V.sub v u) (vs : V.sub v s) :
    FiniteSubset V.toSets v s := by
  obtain ⟨_,l,hl,m,h,i,_⟩ := fin
  obtain ⟨d,o,e⟩ := V.laws.choice v
  refine ⟨vs,d,?_,e⟩
  rcases ord_compare (M := V) o V.omega_ord with bad|ok
  · exact (smaller (M := V) V.omega_card hl
      (ZFCModel.trans (sub_bound bad) (ZFCModel.trans (sym_bound e)
        (ZFCModel.trans (sub_bound sub) ⟨m,h,i⟩)))).elim
  · exact ok

theorem restrict_map (m : V.Map f j b) (sub : V.sub s j) :
    ∃ t, V.Map t s b ∧ ∀ i, V.mem i s → V.app t i = V.app f i := by
  obtain ⟨r,hr⟩ := V.relate s b (V.env f) (fun z => V.atPair (z 2) (z 0) (z 1)) (by int16410)
  obtain ⟨t,h,e⟩ := select hr (fun i hi => ⟨_,m.2 i (sub i hi)⟩)
  exact ⟨t,h,fun i hi => (map_at m (e i hi)).symm⟩

def Pads (V : ZFCModel.{0}) (j s a r : V.obj) :=
  ∀ i, V.mem i j → (V.mem i s → V.app r i = V.app a i) ∧
    (¬ V.mem i s → V.app r i = V.empty)

theorem pad (sub : V.sub s j) (m : V.Map a s V.two) :
    ∃ r, V.Map r j V.two ∧ Pads V j s a r := by
  obtain ⟨R,hR⟩ := V.relate j V.two (push s (push a (V.env V.empty)))
    (fun z => (V.mem (z 0) (z 2) ∧ V.atPair (z 3) (z 0) (z 1)) ∨
      (¬V.mem (z 0) (z 2) ∧ z 1 = z 4)) (by int16410)
  obtain ⟨r,h,e⟩ := select hR (by
    intro i _
    by_cases t : V.mem i s
    · exact ⟨_,(m.2 i t).1,.inl ⟨t,(m.2 i t).2⟩⟩
    · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),.inr ⟨t,rfl⟩⟩)
  refine ⟨r,h,fun i _ => ⟨fun hi => ?_,fun ni => ?_⟩⟩
  · exact (map_at m (((e i (sub i hi)).resolve_right (fun l => l.1 hi)).2)).symm
  · rename_i hij
    exact ((e i hij).resolve_left (fun l => ni l.1)).2

theorem cylinder (alg : Algebra V j x b) (fin : FiniteSubset V.toSets u j)
    (m : V.Map a u V.two) :
    ∃ e, V.mem e b ∧ Cylinder V.toSets x u a e ∧ ∃ r, V.mem r e := by
  obtain ⟨E,h⟩ := V.cut x (push u (V.env a))
    (fun z => ∀ i, V.mem i (z 1) → ∃ w, V.atPair (z 0) i w ∧ V.atPair (z 2) i w)
    (by int16410)
  have c : Cylinder V.toSets x u a E := by
    intro r
    apply (h r).trans
    apply and_congr_right
    intro hr
    have mr := (alg.1 _).mp hr
    constructor
    · intro g i hi
      obtain ⟨_,r',a'⟩ := g i hi
      exact (map_at mr r').trans (map_at m a').symm
    · intro g i hi
      exact ⟨_,(mr.2 _ (fin.1 i hi)).2,(g i hi).symm ▸ (m.2 _ hi).2⟩
  obtain ⟨r,hr,p⟩ := pad (V := V) fin.1 m
  exact ⟨E,alg.2.2.1 _ ⟨u,a,fin,m,c⟩,c,r,
    (c r).mpr ⟨(alg.1 _).mpr hr,fun i hi => (p i (fin.1 i hi)).1 hi⟩⟩

theorem cylinder_unique (h : Cylinder V.toSets x u a e) (g : Cylinder V.toSets x u a d) :
    e = d := V.laws.ext _ _ fun r => (h r).trans (g r).symm

theorem cylinder_compatible (h : Cylinder V.toSets x u a e) (g : Cylinder V.toSets x u f d)
    (ma : V.Map a u V.two) (mf : V.Map f u V.two) (re : V.mem r e) (rd : V.mem r d) :
    a = f := by
  apply V.map_ext ma mf
  intro i hi
  exact (((h _).mp re).2 _ hi).symm.trans (((g _).mp rd).2 _ hi)

theorem partition (alg : Algebra V j x b) (fin : FiniteSubset V.toSets u j) (rx : V.mem r x) :
    ∃! a, V.Map a u V.two ∧ ∃ e, V.mem e b ∧ Cylinder V.toSets x u a e ∧ V.mem r e := by
  obtain ⟨a,ma,read⟩ := restrict_map (V := V) ((alg.1 _).mp rx) fin.1
  obtain ⟨e,he,c,_⟩ := cylinder alg fin ma
  have re := (c r).mpr ⟨rx,fun i hi => (read i hi).symm⟩
  refine ⟨a,⟨ma,e,he,c,re⟩,?_⟩
  rintro f ⟨mf,d,_,h,rd⟩
  exact cylinder_compatible (V := V) h c mf ma rd re

theorem event_empty (a : Algebra V j x b) : V.mem V.empty b :=
  a.2.1.2.2.1 _ _ _ a.2.1.2.1 a.2.1.2.1 (fun w =>
    iff_of_false (V.laws.empty_spec w) (fun h => h.2 h.1))

end IU11121.ProductSpace
