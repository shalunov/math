import IU11121PatternsGround
/-! Bounded choice of an internal sequence of inverse images. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

def Pull (V : ZFCModel.{0}) (x f a s : V.obj) : Prop :=
  ∀ t, V.mem t s ↔ V.mem t x ∧ ∃ y, V.atPair f t y ∧ V.mem y a

theorem dPull (V : ZFCModel.{0}) (x f a s : Nat) :
    V.D (fun z => Pull V (z x) (z f) (z a) (z s)) := by unfold Pull; int16410

theorem pull_iff (m : V.Map f x y) : Pull V x f a s ↔ Pre V.toSets x f a s := by
  refine forall_congr' fun t => iff_congr Iff.rfl (and_congr_right fun h => ?_)
  exact ⟨fun ⟨_,e,r⟩ => (map_at m e).symm ▸ r,fun r => ⟨_,(m.2 _ h).2,r⟩⟩

theorem gather (m : V.Map f x y) (h : V.Map g i b)
    (read : ∀ z, V.mem z i → ∃ s, V.mem s c ∧ Pre V.toSets x f (V.app g z) s) :
    ∃ l, V.Map l i c ∧ ∀ z, V.mem z i → Pre V.toSets x f (V.app g z) (V.app l z) := by
  obtain ⟨R,hR⟩ := V.relate i c (push g (push x (V.env f)))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ Pull V (z 3) (z 4) a (z 1)) (by
      exact D.some ((D.atPair V 6 1 0).both (dPull V 7 8 0 2)))
  obtain ⟨l,ml,v⟩ := select hR (by
    intro z hz
    obtain ⟨s,hs,e⟩ := read z hz
    exact ⟨s,hs,_,(h.2 _ hz).2,(pull_iff (V := V) m).mpr e⟩)
  refine ⟨l,ml,?_⟩
  intro z hz
  obtain ⟨a,t,u⟩ := v z hz
  change V.atPair g z a at t
  rw [map_at h t]
  exact (pull_iff (V := V) m).mp u

theorem union_event (sig : Sigma V.toSets x c) (m : V.Map g V.omega c) :
    ∃ t, V.mem t c ∧ UnionSeq V.toSets g t := by
  obtain ⟨t,h⟩ := V.cut x (push V.omega (V.env g))
    (fun z => ∃ i a, V.mem i (z 1) ∧ V.atPair (z 2) i a ∧ V.mem (z 0) a) (by int16410)
  have u : UnionSeq V.toSets g t := by
    apply (union_iff (V := V) m).mp
    intro r
    refine (h r).trans ⟨And.right,fun k => ⟨?_,k⟩⟩
    obtain ⟨i,a,hi,p,ra⟩ := k
    exact (V.laws.power_spec _ _).mp (sig.1 _ (pair_domain m p).2) r ra
  exact ⟨t,sig.2.2.2 _ _ m u,u⟩

theorem basic_meas (alg : Algebra V j y b) (sig : Sigma V.toSets x c) (m : V.Map f x y)
    (tests : ∀ a, Basic V j y a → ∃ s, V.mem s c ∧ Pre V.toSets x f a s) :
    Meas V.toSets x c y b f := by
  obtain ⟨B,hB⟩ := V.cut b (push c (push x (V.env f)))
    (fun z => ∃ t, V.mem t (z 1) ∧ Pull V (z 2) (z 3) (z 0) t)
    (by exact D.some ((D.atom V 0 2).both (dPull V 3 4 1 0)))
  have read (a) : V.mem a B ↔ V.mem a b ∧ ∃ s, V.mem s c ∧ Pre V.toSets x f a s :=
    (hB a).trans (and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => pull_iff (V := V) m)
  have closed : Sigma V.toSets y B := by
    refine ⟨fun a h => alg.2.1.1 a ((read _).mp h).1,
      (read _).mpr ⟨alg.2.1.2.1,x,sig.2.1,fun z => ⟨fun h => ⟨h,(m.2 _ h).1⟩,And.left⟩⟩,?_,?_⟩
    · intro a d e ha hd diff
      obtain ⟨ma,s,ms,ps⟩ := (read _).mp ha
      obtain ⟨md,t,mt,pt⟩ := (read _).mp hd
      obtain ⟨u,hu⟩ := difference V.laws s t
      refine (read _).mpr ⟨alg.2.1.2.2.1 _ _ _ ma md diff,u,sig.2.2.1 _ _ _ ms mt hu,?_⟩
      intro z
      rw [hu,ps,pt,diff]
      exact ⟨fun h => ⟨h.1.1,h.1.2,fun t => h.2 ⟨h.1.1,t⟩⟩,
        fun h => ⟨⟨h.1,h.2.1⟩,fun t => h.2.2 t.2⟩⟩
    · intro g a mg u
      have mb : V.Map g V.omega b := ⟨mg.1,fun i hi =>
        ⟨((read _).mp (mg.2 i hi).1).1,(mg.2 i hi).2⟩⟩
      obtain ⟨l,ml,sel⟩ := gather (V := V) (c := c) m mg
        (fun i hi => ((read _).mp (mg.2 i hi).1).2)
      obtain ⟨t,mt,ut⟩ := union_event (V := V) sig ml
      refine (read _).mpr ⟨alg.2.1.2.2.2 _ _ mb u,t,mt,?_⟩
      intro z
      rw [ut,u]
      constructor
      · rintro ⟨i,hi,v⟩
        obtain ⟨zx,q⟩ := (sel _ hi z).mp v
        exact ⟨zx,i,hi,q⟩
      · rintro ⟨zx,i,hi,v⟩
        exact ⟨i,hi,(sel _ hi z).mpr ⟨zx,v⟩⟩
  have sub := alg.2.2.2 B closed (fun a h => (read _).mpr ⟨alg.2.2.1 a h, tests a h⟩)
  exact ⟨m,fun a h => ((read _).mp (sub a h)).2⟩

end IU11121.ProductSpace
