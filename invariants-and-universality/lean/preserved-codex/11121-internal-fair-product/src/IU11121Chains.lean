import IU11121CleanBoolean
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

theorem prefix_maps (m : V.Map p V.omega c)
    (cl : ∀ a d t, V.mem a c → V.mem d c → UnionOf V.toSets a d t → V.mem t c) :
    ∃ q, V.Map q V.omega c ∧ Inc V.toSets q ∧
      ∀ n, V.mem n V.omega → Joined V p (V.succ n) (V.app q n) := by
  have ind := V.induct (push c (V.env p)) (fun z =>
    ∃ a k, V.mem a (z 1) ∧ k = V.succ (z 0) ∧ Joined V (z 2) k a)
    (by unfold Joined; sets16410)
  have all : ∀ n, V.mem n V.omega →
      ∃ a k, V.mem a c ∧ k = V.succ n ∧ Joined V p k a := by
    apply ind
    · exact ⟨_,_,(m.2 _ V.laws.infinity.1.1).1,rfl,joined_first (V := V) m⟩
    intro n hn ih
    obtain ⟨a,k,ha,eq,j⟩ := ih
    change k = V.succ n at eq
    subst k
    have h := V.laws.infinity.1.2 _ hn
    obtain ⟨u,un⟩ := union_set V a (V.app p (V.succ n))
    exact ⟨u,_,cl _ _ _ ha (m.2 _ h).1 un,rfl,joined_succ (V := V) m h j un⟩
  obtain ⟨R,hR⟩ := V.relate V.omega c (V.env p) (fun z =>
    ∃ k, k = V.succ (z 0) ∧ Joined V (z 2) k (z 1)) (by unfold Joined; sets16410)
  obtain ⟨q,mq,sel⟩ := select hR (by
    intro n hn
    obtain ⟨a,k,ha,e,j⟩ := all n hn
    exact ⟨a,ha,k,e,j⟩)
  have read (n) (hn : V.mem n V.omega) : Joined V p (V.succ n) (V.app q n) := by
    obtain ⟨k,e,j⟩ := sel _ hn
    change k = V.succ n at e
    subst k
    exact j
  refine ⟨q,mq,?_,read⟩
  intro n hn z h
  have sn := V.laws.infinity.1.2 _ hn
  obtain ⟨i,a,hi,ri⟩ := ((read _ hn) z).mp h
  exact (read _ sn z).mpr ⟨i,a,(V.mem_succ _ _).mpr (.inl hi),ri⟩

theorem prefix_un (m : V.Map p V.omega c) (un : UnionSeq V.toSets p a)
    (read : ∀ n, V.mem n V.omega → Joined V p (V.succ n) (V.app q n)) :
    UnionSeq V.toSets q a := by
  intro z
  rw [un]
  constructor
  · rintro ⟨i,hi,mz⟩
    exact ⟨i,hi,((joined_iff (V := V) m (V.laws.infinity.1.2 _ hi)).mp (read _ hi) z).mpr
      ⟨i,(V.mem_succ _ _).mpr (.inr rfl),mz⟩⟩
  · rintro ⟨i,hi,mz⟩
    have si := V.laws.infinity.1.2 _ hi
    obtain ⟨n,hn,r⟩ := ((joined_iff (V := V) m si).mp (read _ hi) z).mp mz
    exact ⟨n,V.omega_ord.1 _ si _ hn,r⟩

theorem map_widen (m : V.Map p i c) (sub : V.sub c b) : V.Map p i b :=
  ⟨m.1,fun _ hn => ⟨sub _ (m.2 _ hn).1,(m.2 _ hn).2⟩⟩

include P

theorem Data.reaches (mp : V.Map p V.omega b) (ip : Inc V.toSets p) (up : UnionSeq V.toSets p a)
    (hm : 0 < M) : ∃ n, V.mem n V.omega ∧ cost V g a M ≤ cost V g (V.app p n) M := by
  have ab := P.alg.2.1.2.2.2 _ _ mp up
  unfold cost
  rcases below_grid (P.cut ab) hm with e|h
  · exact ⟨_,V.laws.infinity.1.1,by rw [e]; exact N.nonneg _⟩
  obtain ⟨n,hn,m⟩ := (P.continuous mp ip up _).mp h
  exact ⟨n,hn,below_max (P.cut (mp.2 _ hn).1) hm m⟩

theorem Data.clean_increasing (mp : V.Map p V.omega b) (ip : Inc V.toSets p)
    (up : UnionSeq V.toSets p e) (cl : ∀ n, V.mem n V.omega → Clean V b g (V.app p n)) :
    Clean V b g e := by
  have he := P.alg.2.1.2.2.2 _ _ mp up
  apply P.clean_of he 1
  intro t a d ht i s m hm
  obtain ⟨q,⟨mq,iq,cov⟩,eq⟩ := constant_cover (V := V) ht (show V.sub t t from fun _ h => h)
  have uq : UnionSeq V.toSets q t := fun z =>
    ⟨cov z,fun ⟨n,hn,h⟩ => (eq n hn) ▸ h⟩
  obtain ⟨r,mr,ir,read⟩ := cap_maps (V := V) mq mp iq ip (fun _ _ _ => P.cap)
  have ur := cap_maps_un (V := V) mq mp iq ip uq up i read
  obtain ⟨n,hn,h⟩ := P.reaches mr ir ur hm
  have meet := read n hn
  rw [eq _ hn] at meet
  apply (add_le_add_left h _).trans
  apply P.clean_bound (cl _ hn) ht (mr.2 _ hn).1 (P.diff ht he s)
    (fun z hz => ((meet z).mp hz).2) _ (fun z hz => ((meet z).mp hz).1)
    (fun z hz => ((s z).mp hz).1) hm
  exact fun z hz zn => ((s z).mp hz).2 ((up z).mpr ⟨n,hn,zn⟩)

end
end IU11121.ProductSpace

