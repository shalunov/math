import LoomRecursive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem recursive_total (a : Narrow V X Y T L) (k : Ranked V L) (π t : V.obj) :
    ∃ F, Computed V V.omega V.empty V.one π X Y T L t V.omega F ∧
      ∀ i, V.mem i F ↔ V.mem i V.omega ∧ ResultBit V V.omega V.empty V.one π X Y T L t i := by
  let u := push V.omega (push V.empty (push V.one (push π (push X (push Y (push T (push L (V.env t))))))))
  obtain ⟨F,b⟩ := V.cut V.omega u (fun s => ResultBit V (s 1) (s 2) (s 3) (s 4)
    (s 5) (s 6) (s 7) (s 8) (s 9) (s 0)) (by apply result_def)
  change ∀ i, V.mem i F ↔ V.mem i V.omega ∧ ResultBit V V.omega V.empty V.one π X Y T L t i at b
  obtain ⟨B,h⟩ := V.cut V.omega u (fun s => ∃ D H, Computed V (s 1) (s 2) (s 3) (s 4)
    (s 5) (s 6) (s 7) (s 8) (s 9) D H ∧ V.mem (s 0) D)
    (by repeat first | apply computed_def | apply D.some | apply D.both | apply D.atom)
  change ∀ i, V.mem i B ↔ V.mem i V.omega ∧ ∃ D H,
    Computed V V.omega V.empty V.one π X Y T L t D H ∧ V.mem i D at h
  have fs : V.sub F V.omega := fun _ y => ((b _).mp y).1
  have local₂ {D H} (v : Computed V V.omega V.empty V.one π X Y T L t D H) {x} (m : V.mem x D) :
      V.mem x H ↔ V.mem x F := by
    rw [b,and_iff_right (v.2.1.1 _ m)]
    exact ⟨fun p => ⟨D,H,v,m,p⟩,fun ⟨_,_,q,r,s⟩ => (consistent a k q v r m).mp s⟩
  have earlier (i) (m : V.mem i B) (j) (l : V.atPair L i j) (y : V.mem j V.omega) : V.mem j B := by
    obtain ⟨_,_,_,p,r⟩ := (h _).mp m
    exact (h _).mpr ⟨y,_,_,p,p.2.1.2 _ _ r y l⟩
  have eq (i) (m : V.mem i B) : V.mem i F ↔ Computes V V.omega V.empty V.one π X Y T t F i := by
    obtain ⟨n,_,_,p,r⟩ := (h _).mp m
    refine (local₂ p r).symm.trans ((p.2.2 _ r).trans (causal a n p.1 fs ?_))
    intro y l
    exact ⟨fun j => (local₂ p (p.2.1.2 _ _ r (p.1 _ j) l)).mp j,
      fun j => (local₂ p (p.2.1.2 _ _ r (fs _ j) l)).mpr j⟩
  refine ⟨F,⟨fs,⟨refl _,fun _ _ _ m _ => m⟩,fun i l => eq i ?_⟩,b⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨S,d⟩ := V.cut V.omega (V.env B) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x S ↔ V.mem x V.omega ∧ ¬ V.mem x B at d
  obtain ⟨x,m,v⟩ := k S (fun _ h => ((d _).mp h).1) ⟨_,(d _).mpr ⟨l,n⟩⟩
  obtain ⟨x₀,n₀⟩ := (d _).mp m
  obtain ⟨D,z⟩ := V.cut V.omega (push B (V.env x)) (fun s =>
    V.mem (s 0) (s 1) ∨ s 0 = s 2) (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i V.omega ∧ (V.mem i B ∨ i = x) at z
  have prev (j) (p : V.mem j D) (i) (l : V.atPair L j i) (e : V.mem i V.omega) : V.mem i B := by
    rcases ((z _).mp p).2 with a|rfl
    · exact earlier _ a _ l e
    exact Classical.byContradiction fun t => v _ l ((d _).mpr ⟨e,t⟩)
  obtain ⟨H,o⟩ := V.cut V.omega (push F u) (fun s =>
    Computes V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 10) (s 1) (s 0))
    (by apply computes_def)
  change ∀ i, V.mem i H ↔ V.mem i V.omega ∧ Computes V V.omega V.empty V.one π X Y T t F i at o
  have hs : V.sub H V.omega := fun _ i => ((o _).mp i).1
  apply n₀
  refine (h _).mpr ⟨x₀,D,H,⟨hs,⟨fun _ j => ((z _).mp j).1,fun _ _ j y r =>
    (z _).mpr ⟨y,.inl (prev _ j _ r y)⟩⟩,?_⟩,(z _).mpr ⟨x₀,.inr rfl⟩⟩
  intro y j
  have q := ((z _).mp j).1
  rw [o,and_iff_right q]
  apply causal a q fs hs
  intro i l
  rw [o]
  exact ⟨fun u => ⟨fs _ u,(eq _ (prev _ j _ l (fs _ u))).mp u⟩,
    fun u => (eq _ (prev _ j _ l u.1)).mpr u.2⟩

end IU13B2.Dyadic.InternalTree.Loom
