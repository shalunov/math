import IU11121GridAdd
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

theorem inter_field (cl : FieldOf V j x c) (ha : V.mem a c) (hd : V.mem d c)
    (e : Intersection V.toSets a d t) : V.mem t c := by
  obtain ⟨v,dv⟩ := difference V.laws a d
  have z : Diff V.toSets a v t := by intro r; rw [e,dv]; tauto
  have l := (cl a).mp ha
  exact (cl _).mpr (local_diff l (local_diff l ((cl d).mp hd) dv) z)

theorem cap_maps (m : V.Map p V.omega c) (k : V.Map q V.omega c)
    (hp : Inc V.toSets p) (hq : Inc V.toSets q)
    (cl : ∀ a d t, V.mem a c → V.mem d c → Intersection V.toSets a d t → V.mem t c) :
    ∃ g, V.Map g V.omega c ∧ Inc V.toSets g ∧
      ∀ n, V.mem n V.omega → Intersection V.toSets (V.app p n) (V.app q n) (V.app g n) := by
  obtain ⟨r,hr⟩ := V.relate V.omega c (push p (V.env q))
    (fun z => ∃ a b, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) (z 0) b ∧ Intersection V.toSets a b (z 1))
    (by unfold Intersection; int16410)
  obtain ⟨g,mg,sel⟩ := select hr (by
    intro n hn
    obtain ⟨t,h⟩ := intersection V.laws (V.app p n) (V.app q n)
    exact ⟨t,cl _ _ _ (m.2 _ hn).1 (k.2 _ hn).1 h,_,_,(m.2 _ hn).2,(k.2 _ hn).2,h⟩)
  have read (n) (hn : V.mem n V.omega) :
      Intersection V.toSets (V.app p n) (V.app q n) (V.app g n) := by
    obtain ⟨u,v,e,f,h⟩ := sel _ hn
    change V.atPair p n u at e
    change V.atPair q n v at f
    rw [map_at m e,map_at k f]
    exact h
  refine ⟨g,mg,?_,read⟩
  intro n hn r h
  obtain ⟨l,t⟩ := (read _ hn _).mp h
  exact (read _ (V.laws.infinity.1.2 _ hn) _).mpr ⟨hp _ hn r l,hq _ hn r t⟩

theorem cap_maps_un (m : V.Map p V.omega c) (k : V.Map q V.omega c)
    (hp : Inc V.toSets p) (hq : Inc V.toSets q)
    (a1 : UnionSeq V.toSets p a) (a2 : UnionSeq V.toSets q d)
    (meet : Intersection V.toSets a d t)
    (read : ∀ n, V.mem n V.omega → Intersection V.toSets (V.app p n) (V.app q n) (V.app g n)) :
    UnionSeq V.toSets g t := by
  intro r
  rw [meet,a1,a2]
  constructor
  · rintro ⟨⟨i,hi,ri⟩,n,hn,rn⟩
    obtain ⟨l,hl,il,nl⟩ := bound_two (V := V) hi hn
    exact ⟨l,hl,(read _ hl _).mpr ⟨lift_inc (V := V) m hp hl il _ ri,lift_inc (V := V) k hq hl nl _ rn⟩⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨⟨n,hn,((read _ hn _).mp h).1⟩,n,hn,((read _ hn _).mp h).2⟩

include P

theorem Data.cap (ha : V.mem a b) (hd : V.mem d b) (e : Intersection V.toSets a d t) :
    V.mem t b := cap_event V.laws P.alg.2.1 ha hd e

theorem Data.local_add (ha : V.mem a c) (hd : V.mem d c) (di : Disjoint V.toSets a d)
    (un : UnionOf V.toSets a d t) : Add V.toSets (V.app g a) (V.app g d) (V.app g t) := by
  have ht := (P.led.1 _).mpr (local_cup ((P.led.1 _).mp ha) ((P.led.1 _).mp hd) un)
  rw [P.same ha,P.same hd,P.same ht]
  exact score_add P.alg.1 P.led ha hd di un

theorem Data.field_mod (ha : V.mem a c) (hd : V.mem d c)
    (un : UnionOf V.toSets a d t) (meet : Intersection V.toSets a d u) (hm : 0 < M) :
    cost V g t M + cost V g u M ≤ cost V g a M + cost V g d M + (2+1) := by
  obtain ⟨w,dw⟩ := difference V.laws a d
  have hw := (P.led.1 _).mpr (local_diff ((P.led.1 _).mp ha) ((P.led.1 _).mp hd) dw)
  have hu := inter_field P.led.1 ha hd meet
  have dis : Disjoint V.toSets w d := fun z m => ((dw _).mp m).2
  have di : Disjoint V.toSets w u := fun z m n => dis z m ((meet z).mp n).2
  have join : UnionOf V.toSets w d t := by intro r; rw [un,dw]; tauto
  have spl : UnionOf V.toSets w u a := by intro r; rw [dw,meet]; tauto
  have h := (sum_grid (P.cut (P.field hw)) (P.cut (P.field hd)) (P.cut (P.cup (P.field ha) (P.field hd) un))
    (P.local_add hw hd dis join) hm).2
  have z := (sum_grid (P.cut (P.field hw)) (P.cut (P.field hu)) (P.cut (P.field ha))
    (P.local_add hw hu di spl) hm).1
  unfold cost
  grind only

end
end IU11121.ProductSpace

