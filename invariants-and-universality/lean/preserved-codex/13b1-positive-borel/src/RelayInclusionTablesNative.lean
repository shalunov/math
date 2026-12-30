import StemLift
import IU13B1Elementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

/-- Both coordinates of any graph entry of an included set come from
the original model. No assumption on the shape of other entries is needed. -/
theorem actual_inclusion_graph_entry {H : V.obj} {a b : M.obj}
    (e : Inclusion V M) (ab : M.atPair (e.j H) a b) :
    ∃ d f, e.j d = a ∧ e.j f = b ∧ V.atPair H d f := by
  obtain ⟨z,_,eq⟩ := (e.members H (M.ordered a b)).mp ab
  have p : M.mem (M.pair a b) (e.j z) := by
    rw [eq]
    exact (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨r,_,er⟩ := (e.members _ _).mp p
  have ha : M.mem a (e.j r) := by
    rw [er]
    exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have hb : M.mem b (e.j r) := by
    rw [er]
    exact (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨d,_,rfl⟩ := (e.members _ _).mp ha
  obtain ⟨f,_,rfl⟩ := (e.members _ _).mp hb
  exact ⟨d,f,rfl,rfl,(e.graph _ _ _).mp ab⟩

private theorem included_table_ext {U B : V.obj} {T : M.obj}
    (e : Inclusion V M) (sub : M.sub T (e.j U))
    (read : ∀ s, V.mem s B ↔ M.mem (e.j s) T) : e.j B = T := by
  apply M.laws.ext
  intro t
  constructor
  · intro h
    obtain ⟨s,ss,rfl⟩ := (e.members _ _).mp h
    exact (read _).mp ss
  · intro h
    obtain ⟨s,_,rfl⟩ := (e.members _ _).mp (sub _ h)
    exact (e.mem _ _).mpr ((read _).mpr h)

private theorem included_atom {n X U i j : V.obj} {T : M.obj} {b : Prop}
    (e : Inclusion V M) (cu : codes V n X U) (ii : V.mem i n) (jj : V.mem j n)
    (test : atom M (e.j U) T (e.j i) (e.j j) b) :
    ∃ B, e.j B = T ∧ atom V U B i j b := by
  have form : V.D (fun q => ∃ x y, V.atPair (q 0) (q 1) x ∧ V.atPair (q 0) (q 2) y ∧
      ((b ∧ x = y) ∨ (¬b ∧ V.mem x y))) := by
    by_cases hb : b
    · simp only [hb,true_and,not_true_eq_false,false_and,or_false]
      int16410
    · simp only [hb,false_and,not_false_eq_true,true_and,false_or]
      int16410
  obtain ⟨B,r⟩ := V.cut U (push i (V.env j)) _ form
  have old : atom V U B i j b := by
    intro s
    refine (r s).trans (and_congr_right fun su => ?_)
    have sm := (cu s).mp su
    change (∃ x y, V.atPair s i x ∧ V.atPair s j y ∧ ((b ∧ x = y) ∨ (¬b ∧ V.mem x y))) ↔ _
    constructor
    · rintro ⟨x,y,ix,jy,q⟩
      rwa [map_at sm ix,map_at sm jy]
    · exact fun q => ⟨_,_,(sm.2 _ ii).2,(sm.2 _ jj).2,q⟩
  refine ⟨B,included_table_ext (U := U) e (fun _ h => ((test _).mp h).1) ?_,old⟩
  intro s
  rw [old,test,e.mem]
  refine and_congr_right fun su => ?_
  have sm := (cu _).mp su
  rw [lift_app e sm ii,lift_app e sm jj,e.mem]
  exact or_congr (and_congr Iff.rfl ⟨congrArg e.j,e.inj _ _⟩) Iff.rfl

private theorem included_minus {U D : V.obj} {T : M.obj}
    (e : Inclusion V M) (test : minus M (e.j U) (e.j D) T) :
    ∃ B, e.j B = T ∧ minus V U D B := by
  obtain ⟨B,r⟩ := V.cut U (V.env D) (fun q => ¬ V.mem (q 0) (q 1)) (by int16410)
  have old : minus V U D B := r
  refine ⟨B,included_table_ext (U := U) e (fun _ h => ((test _).mp h).1) ?_,old⟩
  intro s
  rw [old,test,e.mem,e.mem]

private theorem included_meet {D F : V.obj} {T : M.obj}
    (e : Inclusion V M) (test : meet M (e.j D) (e.j F) T) :
    ∃ B, e.j B = T ∧ meet V D F B := by
  obtain ⟨B,r⟩ := V.cut D (V.env F) (fun q => V.mem (q 0) (q 1)) (by int16410)
  have old : meet V D F B := r
  refine ⟨B,included_table_ext (U := D) e (fun _ h => ((test _).mp h).1) ?_,old⟩
  intro s
  rw [old,test,e.mem,e.mem]

private theorem included_column {n X U s t i : V.obj}
    (e : Inclusion V M) (cu : codes V n X U)
    (cu' : codes M (e.j n) (e.j X) (e.j U)) :
    column V n X s t i ↔ column M (e.j n) (e.j X) (e.j s) (e.j t) (e.j i) := by
  constructor
  · rintro ⟨sm,tm,agree⟩
    refine ⟨lift_map e sm,lift_map e tm,?_⟩
    intro h hn ne
    obtain ⟨a,an,rfl⟩ := (e.members _ _).mp hn
    rw [lift_app e sm an,lift_app e tm an,agree _ an (fun p => ne (congrArg e.j p))]
  · rintro ⟨sm,tm,agree⟩
    have u := (cu s).mp ((e.mem _ _).mp ((cu' _).mpr sm))
    have v := (cu t).mp ((e.mem _ _).mp ((cu' _).mpr tm))
    refine ⟨u,v,?_⟩
    intro h hn ne
    have p := agree _ ((e.mem _ _).mpr hn) (fun q => ne (e.inj _ _ q))
    rw [lift_app e u hn,lift_app e v hn] at p
    exact e.inj _ _ p

private theorem included_project {n X U D i : V.obj} {T : M.obj}
    (e : Inclusion V M) (cu : codes V n X U)
    (cu' : codes M (e.j n) (e.j X) (e.j U))
    (test : project M (e.j n) (e.j X) (e.j D) (e.j i) T) :
    ∃ B, e.j B = T ∧ project V n X D i B := by
  obtain ⟨B,r⟩ := V.cut U (push D (push n (push i (V.env U))))
    (fun q => ∃ t, V.mem t (q 1) ∧ V.mem t (q 4) ∧ ∀ h, V.mem h (q 2) → h ≠ q 3 →
      ∃ x, V.atPair (q 0) h x ∧ V.atPair t h x) (by int16410)
  change ∀ s, V.mem s B ↔ V.mem s U ∧ ∃ t, V.mem t D ∧ V.mem t U ∧
    ∀ h, V.mem h n → h ≠ i → ∃ x, V.atPair s h x ∧ V.atPair t h x at r
  have old : project V n X D i B := by
    intro s
    refine (r s).trans ?_
    constructor
    · rintro ⟨su,t,td,tu,agree⟩
      have sm := (cu s).mp su
      have tm := (cu t).mp tu
      refine ⟨t,td,sm,tm,?_⟩
      intro h hn ne
      obtain ⟨x,sx,tx⟩ := agree _ hn ne
      exact (map_at sm sx).trans (map_at tm tx).symm
    · rintro ⟨t,td,sm,tm,agree⟩
      refine ⟨(cu _).mpr sm,t,td,(cu _).mpr tm,?_⟩
      intro h hn ne
      exact ⟨_,(sm.2 _ hn).2,(agree _ hn ne).symm ▸ (tm.2 _ hn).2⟩
  have sub : M.sub T (e.j U) := by
    intro s st
    obtain ⟨_,_,sm,_⟩ := (test _).mp st
    exact (cu' _).mpr sm
  refine ⟨B,included_table_ext e sub ?_,old⟩
  intro s
  rw [old,test]
  constructor
  · rintro ⟨t,td,col⟩
    exact ⟨_,(e.mem _ _).mpr td,(included_column e cu cu').mp col⟩
  · rintro ⟨t,td,col⟩
    obtain ⟨u,ud,rfl⟩ := (e.members _ _).mp td
    exact ⟨u,ud,(included_column e cu cu').mpr col⟩

/-- Closure passes through a transitive inclusion once the two assignment
sets have been identified. The ambient model can contain additional sets. -/
theorem actual_inclusion_closed {n X Y U W H : V.obj}
    (e : Inclusion V M) (cu : codes V n X U) (cw : codes V n Y W)
    (cu' : codes M (e.j n) (e.j X) (e.j U)) (cw' : codes M (e.j n) (e.j Y) (e.j W))
    (cl : IU13B1.Large.Closed V n X Y U W H) :
    IU13B1.Large.Closed M (e.j n) (e.j X) (e.j Y) (e.j U) (e.j W) (e.j H) := by
  constructor
  · intro i j ii jj d f test
    obtain ⟨i,iv,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨j,jv,rfl⟩ := (e.members _ _).mp jj
    rcases test with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨d,rfl,da⟩ := included_atom e cu iv jv a
      obtain ⟨f,rfl,fb⟩ := included_atom e cw iv jv b
      exact (e.graph _ _ _).mpr (cl.atoms _ _ iv jv _ _ (.inl ⟨da,fb⟩))
    · obtain ⟨d,rfl,da⟩ := included_atom e cu iv jv a
      obtain ⟨f,rfl,fb⟩ := included_atom e cw iv jv b
      exact (e.graph _ _ _).mpr (cl.atoms _ _ iv jv _ _ (.inr ⟨da,fb⟩))
  · intro d f df p q dp fq
    obtain ⟨d,f,rfl,rfl,h⟩ := actual_inclusion_graph_entry e df
    obtain ⟨p,rfl,mp⟩ := included_minus e dp
    obtain ⟨q,rfl,mq⟩ := included_minus e fq
    exact (e.graph _ _ _).mpr (cl.neg _ _ h _ _ mp mq)
  · intro d f p q df pq a b da fb
    obtain ⟨d,f,rfl,rfl,h⟩ := actual_inclusion_graph_entry e df
    obtain ⟨p,q,rfl,rfl,k⟩ := actual_inclusion_graph_entry e pq
    obtain ⟨a,rfl,ma⟩ := included_meet e da
    obtain ⟨b,rfl,mb⟩ := included_meet e fb
    exact (e.graph _ _ _).mpr (cl.conj _ _ _ _ h k _ _ ma mb)
  · intro i ii d f df p q dp fq
    obtain ⟨i,iv,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨d,f,rfl,rfl,h⟩ := actual_inclusion_graph_entry e df
    obtain ⟨p,rfl,mp⟩ := included_project e cu cu' dp
    obtain ⟨q,rfl,mq⟩ := included_project e cw cw' fq
    exact (e.graph _ _ _).mpr (cl.some _ iv _ _ h _ _ mp mq)

end IU13B2.Dyadic.InternalTree.Loom
