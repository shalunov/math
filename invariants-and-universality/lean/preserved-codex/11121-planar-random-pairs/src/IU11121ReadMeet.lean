import IU11121LexEvaluation
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) {c' f' : V.obj}
    (G : Data V R.bits R.space R.events c' f' R.ν)
    (P : Data V j x b c f g) (Lx : Lens V R.bits R.space j x h p)

theorem read_sub (sub : V.sub a d) (hit : ReadsEvent R j h a) : ReadsEvent R j h d := by
  obtain ⟨q,gq,pr⟩ := hit
  refine ⟨q,gq,fun r hr => ?_⟩
  obtain ⟨t,ht,cp⟩ := pr r hr
  exact ⟨t,sub _ ht,cp⟩

include G P Lx

theorem read_meet (ha : V.mem a b) (hd : V.mem d b) (cap : Intersection V.toSets a d e) :
    ReadsEvent R j h e ↔ ReadsEvent R j h a ∧ ReadsEvent R j h d := by
  refine ⟨fun h => ⟨read_sub R (fun t ht => ((cap t).mp ht).1) h,
    read_sub R (fun t ht => ((cap t).mp ht).2) h⟩,?_⟩
  rintro ⟨l,r⟩
  obtain ⟨u,du⟩ := difference V.laws x a
  obtain ⟨v,dv⟩ := difference V.laws x d
  obtain ⟨w,dw⟩ := difference V.laws x e
  have hu := P.diff P.alg.2.1.2.1 ha du
  have hv := P.diff P.alg.2.1.2.1 hd dv
  obtain ⟨A,hA⟩ := V.relate V.omega b (push u (push v (V.env V.empty)))
    (fun z => (z 0 = z 4 ∧ z 1 = z 2) ∨ (z 0 ≠ z 4 ∧ z 1 = z 3)) (by sets16410)
  obtain ⟨s,ms,ev⟩ := select hA (by
    intro n _
    by_cases e : n = V.empty
    · exact ⟨_,hu,.inl ⟨e,rfl⟩⟩
    exact ⟨_,hv,.inr ⟨e,rfl⟩⟩)
  have split (n) (hn : V.mem n V.omega) :
      (n = V.empty ∧ V.app s n = u) ∨ (n ≠ V.empty ∧ V.app s n = v) := ev n hn
  have seq : UnionSeq V.toSets s w := by
    intro t
    rw [dw,cap]
    constructor
    · rintro ⟨tx,no⟩
      by_cases ta : V.mem t a
      · have o := V.laws.infinity.1.2 _ V.laws.infinity.1.1
        exact ⟨_,o,by rw [((split _ o).resolve_left (fun m => Forcing.one_ne V.laws m.1)).2,dv]
                      exact ⟨tx,fun td => no ⟨ta,td⟩⟩⟩
      exact ⟨_,V.laws.infinity.1.1,by
        rw [((split _ V.laws.infinity.1.1).resolve_right (fun m => m.1 rfl)).2,du]
        exact ⟨tx,ta⟩⟩
    rintro ⟨n,hn,h⟩
    rcases split n hn with ⟨_,eq⟩|⟨_,eq⟩
    · rw [eq,du] at h; tauto
    rw [eq,dv] at h; tauto
  by_contra no
  obtain ⟨n,hn,h⟩ := (read_union P R G Lx ms seq).mp
    ((read_negative P R G Lx (P.cap ha hd cap) dw).mpr no)
  rcases split n hn with ⟨_,eq⟩|⟨_,eq⟩
  · rw [eq] at h; exact (read_negative P R G Lx ha du).mp h l
  rw [eq] at h; exact (read_negative P R G Lx hd dv).mp h r

theorem read_equimass (ha : V.mem a b) (hd : V.mem d b) (sub : V.sub a d)
    (eq : V.app g a = V.app g d) : ReadsEvent R j h a ↔ ReadsEvent R j h d := by
  refine ⟨read_sub R sub,?_⟩
  intro h
  by_contra no
  obtain ⟨s,ds⟩ := difference V.laws x a
  obtain ⟨t,dt⟩ := difference V.laws d a
  have hit := (read_negative P R G Lx ha ds).mpr no
  have cap : Intersection V.toSets d s t := by
    intro z
    rw [dt,ds]
    exact ⟨fun q => ⟨q.1,P.sub hd z q.1,q.2⟩,fun q => ⟨q.1,q.2.2⟩⟩
  have ht := P.diff hd ha dt
  have emp := P.cut (event_empty P.alg)
  rw [P.empty] at emp
  have nil : V.app g t = V.empty := by
    apply empty_bound (V := V)
    apply reflect_sub (P.cut ht) emp 1
    intro m hm
    have h' := (P.partition_cost hd ha sub dt hm).1
    unfold cost at h'
    rw [eq] at h'
    rw [idx_zero V hm emp,zero_add]
    grind only
  exact avoids_null P R G ht nil Lx.mh Lx.ih
    ((read_meet R G P Lx hd (P.diff P.alg.2.1.2.1 ha ds) cap).mpr ⟨h,hit⟩)

end
end IU11121.ProductSpace
