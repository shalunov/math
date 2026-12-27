import IU11121PartialSums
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

theorem Prefixes.increasing (h : Prefixes V b p q) : Inc V.toSets q :=
  fun _ hn z m => (h.2.2 _ hn z).mpr (.inl m)

theorem Prefixes.read (h : Prefixes V b p q) (mp : V.Map p V.omega b) :
    ∀ n, V.mem n V.omega → Joined V p n (V.app q n) := by
  have ind := V.induct (push p (V.env q)) (fun z =>
    ∃ a, V.atPair (z 2) (z 0) a ∧ Joined V (z 1) (z 0) a) (by unfold Joined; int16410)
  have step : ∀ n, V.mem n V.omega → ∃ a, V.atPair q n a ∧ Joined V p n a := by
    apply ind
    · refine ⟨_,(h.1.2 _ V.laws.infinity.1.1).2,?_⟩
      change Joined V p V.empty (V.app q V.empty)
      rw [h.2.1]
      exact fun z => iff_of_false (V.laws.empty_spec _) (fun ⟨i,_,hi,_⟩ => V.laws.empty_spec i hi)
    intro n hn ih
    obtain ⟨a,qa,ja⟩ := ih
    change V.atPair q n a at qa
    rw [← map_at h.1 qa] at ja
    exact ⟨_,(h.1.2 _ (V.laws.infinity.1.2 _ hn)).2,joined_succ (V := V) mp hn ja (h.2.2 _ hn)⟩
  intro n hn
  obtain ⟨a,qa,ja⟩ := step n hn
  rwa [map_at h.1 qa]

theorem Prefixes.union (h : Prefixes V b p q) (mp : V.Map p V.omega b)
    (un : UnionSeq V.toSets p a) : UnionSeq V.toSets q a := by
  intro z
  rw [un]
  constructor
  · rintro ⟨n,hn,zn⟩
    exact ⟨_,V.laws.infinity.1.2 _ hn,(h.2.2 _ hn _).mpr (.inr zn)⟩
  · rintro ⟨n,hn,m⟩
    obtain ⟨i,hi,zi⟩ := ((joined_iff (V := V) mp hn).mp (h.read mp n hn) z).mp m
    exact ⟨i,V.omega_ord.1 _ hn _ hi,zi⟩

def Apart (V : ZFCModel.{0}) (p : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ i, V.mem i n → Disjoint V.toSets (V.app p i) (V.app p n)

theorem Prefixes.apart (h : Prefixes V b p q) (mp : V.Map p V.omega b) (di : Apart V p)
    (hn : V.mem n V.omega) : Disjoint V.toSets (V.app q n) (V.app p n) := by
  intro z m
  obtain ⟨i,hi,zi⟩ := ((joined_iff (V := V) mp hn).mp (h.read mp n hn) z).mp m
  exact di _ hn _ hi z zi

include P

theorem Data.differences (mp : V.Map p V.omega b) (qs : Prefixes V b p q) :
    ∃ r, V.Map r V.omega b ∧ Apart V r ∧ Prefixes V b r q ∧
      ∀ n, V.mem n V.omega → Diff V.toSets (V.app p n) (V.app q n) (V.app r n) := by
  obtain ⟨R,hR⟩ := V.relate V.omega b (push p (V.env q)) (fun z =>
    ∃ a d, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) (z 0) d ∧ Diff V.toSets a d (z 1))
    (by unfold Diff; int16410)
  obtain ⟨r,mr,sel⟩ := select hR (by
    intro n hn
    obtain ⟨t,df⟩ := difference V.laws (V.app p n) (V.app q n)
    exact ⟨t,P.diff (mp.2 _ hn).1 (qs.1.2 _ hn).1 df,_,_,(mp.2 _ hn).2,(qs.1.2 _ hn).2,df⟩)
  have df (n) (hn : V.mem n V.omega) : Diff V.toSets (V.app p n) (V.app q n) (V.app r n) := by
    obtain ⟨a,d,pa,qd,u⟩ := sel _ hn
    change V.atPair p n a at pa
    change V.atPair q n d at qd
    rw [map_at mp pa,map_at qs.1 qd]
    exact u
  refine ⟨r,mr,?_,⟨qs.1,qs.2.1,?_⟩,df⟩
  · intro n hn i hi z zi zn
    have iw := V.omega_ord.1 _ hn _ hi
    exact ((df _ hn z).mp zn).2 (((joined_iff (V := V) mp hn).mp (qs.read mp n hn) z).mpr
      ⟨i,hi,((df _ iw _).mp zi).1⟩)
  · intro n hn z
    rw [qs.2.2 n hn,df n hn]
    tauto

theorem Data.prefix_charges (mp : V.Map p V.omega b) (qs : Prefixes V b p q)
    (di : Apart V p) :
    ∃ s, Totals V g p s ∧ ∀ n, V.mem n V.omega → V.app s n = V.app g (V.app q n) := by
  obtain ⟨d,mg⟩ := P.ext.1
  obtain ⟨R,hR⟩ := V.relate V.omega d (push q (V.env g)) (fun z =>
    ∃ a, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) a (z 1)) (by int16410)
  obtain ⟨s,ms,sel⟩ := select hR (by
    intro n hn
    have h := mg.2 _ (qs.1.2 _ hn).1
    exact ⟨_,h.1,_,(qs.1.2 _ hn).2,h.2⟩)
  have rd (n) (hn : V.mem n V.omega) : V.app s n = V.app g (V.app q n) := by
    obtain ⟨a,qa,ga⟩ := sel n hn
    change V.atPair q n a at qa
    change V.atPair g a (V.app s n) at ga
    rw [map_at qs.1 qa,map_at mg ga]
  refine ⟨s,⟨⟨_,ms⟩,?_,?_⟩,rd⟩
  · rw [rd _ V.laws.infinity.1.1,qs.2.1,P.empty]
  · intro n hn
    rw [rd _ hn,rd _ (V.laws.infinity.1.2 _ hn)]
    exact ⟨P.cut (qs.1.2 _ hn).1,P.additive (qs.1.2 _ hn).1 (mp.2 _ hn).1 (qs.apart mp di hn)
      (qs.2.2 _ hn)⟩

end
end IU11121.ProductSpace

