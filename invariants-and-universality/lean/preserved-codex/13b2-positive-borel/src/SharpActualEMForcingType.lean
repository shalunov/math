import SharpActualEMPointTheory
import SharpActualEMTailLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I J : V.obj → Prop} {B γ i : V.obj}
theorem sharp_actual_em_class_slots (V : ZFCModel.{0}) (f : Formula) :
    ∃ k : Nat, ∀ (U : V.obj → Prop) (s t : Nat → V.obj), (∀ i, i < k → s i = t i) →
      (sharpClassSat V.mem U s f ↔
        sharpClassSat V.mem U t f) := by
  induction f with
  | eq i j | mem i j =>
    refine ⟨i+j+1,fun _ s t h => ?_⟩
    simp only [sharpClassSat,h i (by omega),h j (by omega)]
  | bot => exact ⟨0,fun _ _ _ _ => Iff.rfl⟩
  | imp _ _ ia ib =>
    obtain ⟨k,hk⟩ := ia
    obtain ⟨m,hm⟩ := ib
    exact ⟨k+m,fun U s t h => imp_congr (hk U s t (fun n _ => h n (by omega)))
      (hm U s t (fun n _ => h n (by omega)))⟩
  | all p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,fun U s t h => ?_⟩
    have e (x : V.obj) := hk U (push x s) (push x t) (by
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact h _ (by omega))
    exact ⟨fun yes x xu => (e x).mp (yes x xu),fun yes x xu => (e x).mpr (yes x xu)⟩

def sharpEMSequence (V : ZFCModel.{0}) (J : V.obj → Prop) (i : V.obj) (s : Nat → V.obj) : Prop :=
  (∀ n, J (s n) ∧ ¬ V.mem (s n) i) ∧ ∀ n m, n < m → V.mem (s n) (s m)

theorem sharp_actual_em_sequence_good {s t : Nat → V.obj}
    (good : goodAt V I J (fun x => x = B)) (ji : J i) (gi : V.mem γ i)
    (ss : sharpEMSequence V J i s) (tt : sharpEMSequence V J i t) (p : Formula) :
    sharpClassSat V.mem I (push B (push γ s)) p ↔
      sharpClassSat V.mem I (push B (push γ t)) p := by
  obtain ⟨k,bound⟩ := sharp_actual_em_class_slots V p
  let clip (r : Nat → V.obj) (n : Nat) := if n < k then r n else B
  have same (r : Nat → V.obj) :
      sharpClassSat V.mem I (push B (push γ r)) p ↔
      sharpClassSat V.mem I (push B (push γ (clip r))) p := by
    apply bound
    intro n hn
    rcases n with _|_|n
    · rfl
    · rfl
    · exact (ite_eq_left (show n < k by omega)).symm
  let pre (r : Nat → V.obj) : Fin k → V.obj := fun a => r a.val
  have later' (r : Nat → V.obj) (seq : sharpEMSequence V J i r) : later V J i (pre r) :=
    ⟨fun _ => seq.1 _,fun _ _ h => seq.2 _ _ h⟩
  refine (same s).trans (Iff.trans (good _ ji k _ _ (later' s ss) (later' t tt)
    _ _ ?_ p) (same t).symm)
  intro n
  rcases n with _|_|n
  · exact .inl ⟨rfl,.inl rfl⟩
  · exact .inl ⟨rfl,.inr gi⟩
  · by_cases h : n < k
    · exact .inr ⟨⟨n,h⟩,(ite_eq_left h).symm,(ite_eq_left h).symm⟩
    · change varies V i (fun x => x = B) (pre s) (pre t) (clip s n) (clip t n)
      simp only [clip,ite_eq_right h]
      exact .inl ⟨rfl,.inl rfl⟩

/-- A single internal type set at a genuine image cut. Its ordinary
projections work for every external increasing sequence above i.
Equality on arbitrary nonstandard formula codes is not asserted. -/
theorem sharp_actual_em_forcing_type_above (og : V.Ordinal γ)
    (tail : forcingTail V I J (fun z => z = B) γ) (k : V.obj) (ok : V.Ordinal k) :
    ∃ i a U C E S g σ r, V.mem k i ∧ J r ∧ V.mem i r ∧ sharpEMPointAssignment V B γ U r g ∧
      (∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) → J (V.app g n) ∧ ¬ V.mem (V.app g n) i) ∧
      J i ∧ J a ∧ V.mem i a ∧
      imageCut V I (fun z => z = B) a U ∧ sharpEMTicketFrame V B U C E S ∧
      V.Map g V.omega U ∧ typeTruth V C S g σ ∧
      (∃ s, sharpEMSequence V J i s ∧ sharpExternalEnv V g = push B (push γ s)) ∧
      ∀ p : Formula, ∃ c, V.mem c C ∧
        (∀ b, V.Map b V.omega U →
          (V.atPair S c b ↔ sharpClassSat V.mem I (sharpExternalEnv V b) p)) ∧
        ∀ t, sharpEMSequence V J i t →
          (V.mem c σ ↔ sharpClassSat V.mem I (push B (push γ t)) p) := by
  obtain ⟨F,_,fm,block,incr⟩ := tail.blocks (V.succ V.omega) k (sharp_em_succ_ordinal V.omega_ord) ok
  have cap : V.mem V.omega (V.succ V.omega) := (V.mem_succ _ _).mpr (.inr rfl)
  have liftN (n : V.obj) (nw : V.mem n V.omega) : V.mem n (V.succ V.omega) :=
    (V.mem_succ _ _).mpr (.inl nw)
  have tags (n : Nat) := liftN _ (emCompiler_sharp_tag_natural V n)
  have ja := (block _ cap).1
  have ji := (block _ (tags 0)).1
  obtain ⟨U,cut,tables⟩ := tail.cuts _ ja
  obtain ⟨p,T,syn,full,_,_⟩ := (tables B).data
  have frame : sharpEMTicketFrame V B U T.C T.E T.S := ⟨T,p,syn,full,rfl,rfl,rfl⟩
  have ord (n : V.obj) (nw : V.mem n V.omega) := tail.ord _ (block _ (liftN n nw)).1
  have inside (n : V.obj) (nw : V.mem n V.omega) : V.mem (V.app F n) U :=
    (cut.2.2.1 _ (ord n nw).1).mpr (incr _ _ (liftN n nw) cap nw)
  obtain ⟨g,assn,keep⟩ := sharp_actual_em_point_assignment_of_block
    (cut.2.1 B rfl) ((cut.2.2.1 γ og).mpr (tail.ord _ ja).2) fm
    (fun n nw => ⟨inside _ nw,ord n nw⟩) (fun _ _ hn hm => incr _ _ (liftN _ hn) (liftN _ hm))
  obtain ⟨σ,ty⟩ := actual_type_section V T.C T.S g
  let s (n : Nat) := V.app F (sharpTag V (n+2))
  have seq : sharpEMSequence V J (V.app F (sharpTag V 0)) s := by
    refine ⟨fun n => ⟨(block _ (tags (n+2))).1,?_⟩,fun n m nm =>
      incr _ _ (tags _) (tags _) (emCompiler_sharp_tag_lt V _ _ (Nat.add_lt_add_right nm 2))⟩
    have e := incr _ _ (tags 0) (tags (n+2)) (emCompiler_sharp_tag_lt V 0 _ (by omega))
    exact fun bad => IU16410.not_self V _ ((tail.ord _ ji).1.1 _ bad _ e)
  have env : sharpExternalEnv V g = push B (push γ s) := by
    funext n
    rcases n with _|_|n
    · exact map_at assn.1 assn.2.1
    · exact map_at assn.1 assn.2.2.1
    · refine keep _ (emCompiler_sharp_tag_natural V (n+2)) ?_
      intro h
      obtain ⟨k,e⟩ := (sharp_actual_em_tag_members V 2 _).mp h
      have eq := emCompiler_sharp_tag_injective V e
      omega
  have moving (n : V.obj) (nw : V.mem n V.omega) (high : ¬ V.mem n (sharpTag V 2)) :
      J (V.app g n) ∧ ¬ V.mem (V.app g n) (V.app F (sharpTag V 0)) := by
    rw [keep n nw high]
    have zt := emCompiler_sharp_tag_lt V 0 2 (by omega)
    have zn : V.mem (sharpTag V 0) n := by
      rcases V.omega_ord.2.2 _ _ (emCompiler_sharp_tag_natural V 2) nw with eq|lt|lt
      · exact eq ▸ zt
      · exact (ord_mem V.omega_ord nw).1 _ lt _ zt
      · exact (high lt).elim
    have lt := incr _ _ (tags 0) (liftN _ nw) zn
    exact ⟨(block _ (liftN _ nw)).1,fun bad => IU16410.not_self V _ ((tail.ord _ ji).1.1 _ bad _ lt)⟩
  refine ⟨_,_,U,T.C,T.E,T.S,g,σ,_,(block _ (tags 0)).2,(block _ (tags 2)).1,
    incr _ _ (tags 0) (tags 2) (emCompiler_sharp_tag_lt V 0 2 (by omega)),assn,moving,ji,ja,incr _ _ (tags 0) cap (emCompiler_sharp_tag_natural V 0),
    cut,frame,assn.1,ty,⟨s,seq,env⟩,fun p => ?_⟩
  obtain ⟨c,row⟩ := sharp_actual_em_uniform_ordinary_row V 0 p
  obtain ⟨cc,read⟩ := row _ _ _ _ _ frame
  have actual (b : V.obj) (bm : V.Map b V.omega U) :
      V.atPair T.S c b ↔ sharpClassSat V.mem I (sharpExternalEnv V b) p :=
    (read b bm).trans (cut.2.2.2.2 _ (fun n => (bm.2 _ (emCompiler_sharp_tag_natural V n)).1) p)
  refine ⟨c,cc,actual,fun t ht => ?_⟩
  have h := (ty c).trans ((and_iff_right cc).trans (actual g assn.1))
  rw [env] at h
  exact h.trans (sharp_actual_em_sequence_good tail.good ji (tail.ord _ ji).2 seq ht p)

theorem sharp_actual_em_forcing_type (og : V.Ordinal γ)
    (tail : forcingTail V I J (fun z => z = B) γ) :
    ∃ i a U C E S g σ, J i ∧ J a ∧ V.mem i a ∧
      imageCut V I (fun z => z = B) a U ∧ sharpEMTicketFrame V B U C E S ∧
      V.Map g V.omega U ∧ typeTruth V C S g σ ∧
      (∃ s, sharpEMSequence V J i s ∧ sharpExternalEnv V g = push B (push γ s)) ∧
      ∀ p : Formula, ∃ c, V.mem c C ∧
        (∀ b, V.Map b V.omega U →
          (V.atPair S c b ↔ sharpClassSat V.mem I (sharpExternalEnv V b) p)) ∧
        ∀ t, sharpEMSequence V J i t →
          (V.mem c σ ↔ sharpClassSat V.mem I (push B (push γ t)) p) := by
  obtain ⟨i,a,U,C,E,S,g,σ,_,_,_,_,_,_,h⟩ := sharp_actual_em_forcing_type_above og tail γ og
  exact ⟨i,a,U,C,E,S,g,σ,h⟩

end IU13B2.Dyadic.InternalTree.Loom
