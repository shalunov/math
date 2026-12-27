import IU11121CylinderTest
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

variable {F' : W.obj}

theorem Bundle.restrict (bu : Bundle V k i j h) (sub : V.sub s k) :
    ∃ H, Bundle V s i j H ∧ ∀ a, V.mem a s → V.app H a = V.app h a := by
  obtain ⟨_,mh⟩ := bu.1
  obtain ⟨H,mH,v⟩ := restrict_map (V := V) mh sub
  refine ⟨H,⟨⟨_,mH⟩,fun a ha => ?_,?_⟩,v⟩
  · rw [v _ ha]; exact bu.2.1 _ (sub _ ha)
  intro a d z w ha hd hz hw e
  rw [v _ ha,v _ hd] at e
  exact bu.2.2 _ _ _ _ (sub _ ha) (sub _ hd) hz hw e

def EventTest {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (F' : W.obj) (i y b' g' h : V.obj) (T : W.obj) :=
  Interprets R i h b' T ∧
  (∀ u a d, FiniteSubset V.toSets u i → V.Map a u V.two → Cylinder V.toSets y u a d →
    (W.mem (R.old d) T ↔ ∀ z, V.mem z u → W.app F' (R.old (V.app h z)) = R.old (V.app a z))) ∧
  (∀ d a, V.mem d b' → Diff V.toSets y d a →
    (W.mem (R.old a) T ↔ ¬ W.mem (R.old d) T)) ∧
  (∀ p a, V.Map p V.omega b' → UnionSeq V.toSets p a →
    (W.mem (R.old a) T ↔ ∃ n, W.mem n W.omega ∧ W.mem (W.app (R.old p) n) T)) ∧
  ∃ p, Lens V R.bits R.space i y h p ∧ Meas V.toSets R.space R.events y b' p ∧
    ∀ d, V.mem d b' → ∃ a, V.mem a R.events ∧ Pre V.toSets R.space p d a ∧
      V.app R.ν a = V.app g' d ∧ Factor V R.bits R.space R.events a ∧
      (W.mem (R.old d) T ↔ W.mem (R.old a) R.G)

include G Q in
theorem actual_event_test (arr : ArrayBit R F') (mh : V.Map h i R.bits) (ih : V.InjOn h i) :
    ∃ T, EventTest R F' i y b' g' h T := by
  obtain ⟨T,test⟩ := ground_truth_set Q R mh
  obtain ⟨p,mp,v⟩ := project_map G.alg.1 Q.alg.1 mh
  have ls : Lens V R.bits R.space i y h p := ⟨mh,ih,mp,v⟩
  refine ⟨T,test,?_,?_,?_,p,ls,ls.meas G Q,?_⟩
  · intro u a d fin ma cy
    exact (test.2 _ (Q.alg.2.2.1 _ ⟨u,a,fin,ma,cy⟩)).trans (read_cylinder Q R G arr mh ih fin ma cy)
  · intro d a hd df
    rw [test.2 a (Q.diff Q.alg.2.1.2.1 hd df),test.2 d hd,read_negative Q R G ls hd df]
  · intro w a mw un
    rw [test.2 _ (Q.alg.2.1.2.2.2 _ _ mw un),read_union Q R G ls mw un]
    constructor
    · rintro ⟨n,hn,h⟩
      exact ⟨R.old n,by rw [← lift_omega R,lift_mem]; exact hn,by
        rw [(lift_map R mw).2 _ hn,test.2 _ (mw.2 _ hn).1]; exact h⟩
    rintro ⟨n,hn,h⟩
    obtain ⟨z,hz,rfl⟩ := (R.membership V.omega n).mp ((lift_omega R).symm ▸ hn)
    rw [(lift_map R mw).2 _ hz,test.2 _ (mw.2 _ hz).1] at h
    exact ⟨z,hz,h⟩
  intro d hd
  obtain ⟨a,ha,pr,eq,fac⟩ := ls.law_readout G Q hd
  exact ⟨a,ha,pr,eq,fac,(test.2 _ hd).trans (read_iff_filter Q R G hd ls pr)⟩

def PairTests {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (F' : W.obj) (i y b' g' l H : V.obj) :=
  Bundle V k i R.bits H ∧ (∀ z, V.mem z k → Col V (V.app H z) i l z) ∧
  (∀ z, V.mem z k → ∃ T, EventTest R F' i y b' g' (V.app H z) T) ∧
  (∀ d, V.mem d b' → V.app g' d = V.empty → ∀ z, V.mem z k → ¬ ReadsEvent R i (V.app H z) d) ∧
  (∀ d, Positive V.toSets b' g' d → ∀ s, V.sub s k → ¬ FiniteSet V s →
    ∃ z, V.mem z s ∧ ReadsEvent R i (V.app H z) d)

include G Q in
theorem all_blocks (arr : ArrayBit R F') (ml : V.Map l i V.omega) (il : V.InjOn l i) :
    ∃ H, PairTests R F' i y b' g' l H := by
  obtain ⟨H,bu,read⟩ := columns R.product.1 (fun _ h => h) ml il
  refine ⟨H,bu,read,fun z hz =>
    actual_event_test Q R G arr (bu.2.1 z hz).1 (bu.2.1 z hz).2,?_,?_⟩
  · intro d hd e z hz
    exact avoids_null Q R G hd e (bu.2.1 z hz).1 (bu.2.1 z hz).2
  intro d hd s sk big
  obtain ⟨H',bh,eq⟩ := bu.restrict sk
  obtain ⟨z,hz,t⟩ := bundle_hits Q R G hd bh big
  exact ⟨z,hz,eq _ hz ▸ t⟩

end
end IU11121.ProductSpace
