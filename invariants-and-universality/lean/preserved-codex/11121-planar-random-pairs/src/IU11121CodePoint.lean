import IU11121CodeRules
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

theorem lift_copies (mh : V.Map h i j) (mr : V.Map r j V.two) (mt : V.Map t i V.two) :
    Copies W (R.old h) (R.old r) (R.old i) (R.old t) ↔ Copies V h r i t := by
  have hh := lift_map R mh
  have rr := lift_map R mr
  have tt := lift_map R mt
  rw [lift_two] at rr tt
  rw [copies_iff (V := W) hh.1 rr.1 tt.1 (fun _ m => m) (fun z hz => (hh.1.2 _ hz).1),
    copies_iff (V := V) mh mr mt (fun _ m => m) (fun z hz => (mh.2 _ hz).1)]
  constructor
  · intro e z hz
    have s := e (R.old z) ((lift_mem R _ _).mpr hz)
    rw [hh.2 _ hz,rr.2 _ (mh.2 _ hz).1,tt.2 _ hz] at s
    exact R.inj _ _ s
  intro e z hz
  obtain ⟨v,hv,rfl⟩ := (R.membership _ _).mp hz
  rw [hh.2 _ hv,rr.2 _ (mh.2 _ hv).1,tt.2 _ hv,e _ hv]

def Interprets {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (i h b : V.obj) (T : W.obj) :=
  W.sub T (R.old b) ∧ ∀ d, V.mem d b → (W.mem (R.old d) T ↔ ReadsEvent R i h d)

include Q in
theorem ground_truth_set (mh : V.Map h i R.bits) : ∃ T, Interprets R i h b' T := by
  obtain ⟨T,ht⟩ := W.cut (R.old b') (push R.G (push (R.old i) (W.env (R.old h))))
    (fun z => ∃ q, W.mem q (z 1) ∧ Draw W (z 2) (z 3) (z 0) q) (by unfold Draw Copies; sets16410)
  refine ⟨T,fun _ m => ((ht _).mp m).1,?_⟩
  intro d hd
  have map (z) (hz : V.mem z d) := (Q.alg.1 z).mp (Q.sub hd z hz)
  rw [ht,and_iff_right ((lift_mem R _ _).mpr hd)]
  constructor
  · rintro ⟨q,gq,draw⟩
    obtain ⟨a,va,rfl⟩ := R.conditions _ gq
    refine ⟨a,gq,fun r hr => ?_⟩
    obtain ⟨t,mt,cp⟩ := draw (R.old r) ((lift_mem R _ _).mpr hr)
    obtain ⟨z,hz,rfl⟩ := (R.membership _ _).mp mt
    have mr := (R.product.2.1 _).mp ((V.laws.power_spec _ _).mp
      (R.product.2.2.2.1.1.1 a va.1) _ hr)
    exact ⟨z,hz,(lift_copies R mh mr (map _ hz)).mp cp⟩
  rintro ⟨a,ag,draw⟩
  refine ⟨R.old a,ag,?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := (R.membership _ _).mp hr
  obtain ⟨z,hz,cp⟩ := draw t ht
  have mt := (R.product.2.1 _).mp ((V.laws.power_spec _ _).mp
    (R.product.2.2.2.1.1.1 a (in_ground R ag).1) _ ht)
  exact ⟨_,(lift_mem R _ _).mpr hz,(lift_copies R mh mt (map _ hz)).mpr cp⟩

theorem Data.for_bits (V : ZFCModel.{0}) (j : V.obj) :
    ∃ x b c f g, Data V j x b c f g := by
  obtain ⟨x,b,h⟩ := build V j
  obtain ⟨c,f,l⟩ := ledger V j x
  obtain ⟨_,mf⟩ := l.2.1
  obtain ⟨g,e⟩ := outer_map (V := V) b mf
  exact ⟨x,b,c,f,g,h,l,e⟩

end
end IU11121.ProductSpace
