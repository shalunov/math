import IU13BLzIntervalsSequence

/-! Internal compactness of the closed intervals. The finite subcover
is itself a set of the model with an injection into one of its naturals. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a c I r t O F o : M.obj}

def Finite (M : ZFCModel.{u}) (o F : M.obj) : Prop :=
  ∃ n, M.mem n o ∧ M.AtMost F n

theorem finite_add (h : Finite M M.omega F) (x : M.obj) :
    ∃ E, Finite M M.omega E ∧ ∀ y, M.mem y E ↔ M.mem y F ∨ y = x := by
  obtain ⟨n,m,f,hf,i⟩ := h
  have small := ZFCModel.trans (show M.AtMost F n from ⟨f,hf,i⟩)
    (sub_bound (M.omega_ord.1 _ m))
  obtain ⟨E,_,p⟩ := small_add small x
  obtain ⟨R,H⟩ := M.relate E (M.succ n) (push f (push x (M.env n)))
    (fun b => M.atPair (b 2) (b 0) (b 1) ∨ (b 0 = b 3 ∧ b 1 = b 4)) (by int16410)
  change M.Rel E (M.succ n) R (fun y z => M.atPair f y z ∨ (y = x ∧ z = n)) at H
  refine ⟨E,⟨_,M.laws.infinity.1.2 _ m,disjoint_codes H ?_ ?_⟩,p⟩
  · intro y hy
    rcases (p _).mp hy with k|k
    · exact ⟨_,(M.mem_succ _ _).mpr (.inl (hf.2 _ k).1),.inl (hf.2 _ k).2⟩
    · exact ⟨_,(M.mem_succ _ _).mpr (.inr rfl),.inr ⟨k,rfl⟩⟩
  · rintro u v z _ _ _ (b|⟨b,rfl⟩) (d|⟨d,e⟩)
    · exact i _ _ (pair_domain hf b).1 (pair_domain hf d).1 ((map_at hf b).trans (map_at hf d).symm)
    · exact (not_self M n (e ▸ (pair_domain hf b).2)).elim
    · exact (not_self M _ (pair_domain hf d).2).elim
    · exact b.trans d.symm

def Compact (M : ZFCModel.{u}) (I r : M.obj) : Prop :=
  ∀ O, M.sub O r → (∀ x, M.mem x I → ∃ V, M.mem V O ∧ M.mem x V) →
    ∃ F, M.sub F O ∧ Finite M M.omega F ∧ ∀ x, M.mem x I → ∃ V, M.mem V F ∧ M.mem x V

def Before (M : ZFCModel.{u}) (order I O o y : M.obj) : Prop :=
  ∃ F, M.sub F O ∧ Finite M o F ∧ ∀ x, M.mem x I → M.atPair order x y →
    ∃ V, M.mem V F ∧ M.mem x V

theorem compact (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hc : M.mem c L.X) (ac : L.le a c)
    (s : Segment M L.X L.order a c I) (sp : Subspace M I t r) : Compact M I r := by
  intro G m h
  obtain ⟨C,k⟩ := M.cut I (push L.order (push I (push G (M.env M.omega))))
    (fun p => Before M (p 1) (p 2) (p 3) (p 4) (p 0)) (by unfold Before Finite; sets16410)
  change ∀ y, M.mem y C ↔ M.mem y I ∧ Before M L.order I G M.omega y at k
  have start : M.mem a C := by
    refine (k a).mpr ⟨(s _).mpr ⟨ha,.inl rfl,ac⟩,M.empty,
      fun _ y => (M.laws.empty_spec _ y).elim,⟨_,M.laws.infinity.1.1,M.refl_bound _⟩,?_⟩
    exact fun _ u v => (not_back l v ((s _).mp u).2.1).elim
  have inside (z) (hz : M.mem z C) := (s _).mp ((k _).mp hz).1
  obtain ⟨x,hx,upper,least⟩ := l.complete C (fun _ y => (inside _ y).1) ⟨_,start⟩
    ⟨c,hc,fun _ y => (inside _ y).2.2⟩
  have xc := least c hc (fun _ y => (inside _ y).2.2)
  have xi := (s x).mpr ⟨hx,upper _ start,xc⟩
  obtain ⟨V,v,xv⟩ := h _ xi
  obtain ⟨W,w,j⟩ := (sp _).mp (m _ v)
  obtain ⟨u,b,hu,hb,ux,xb,p⟩ := ((top _).mp w).2 _ ((j _).mp xv).2
  have n : ∃ y, M.mem y C ∧ L.lt u y := by
    apply Classical.byContradiction
    intro no
    exact not_back l ux (least u hu (fun y hy => to_left l (inside _ hy).1 hu
      (fun q => no ⟨y,hy,q⟩)))
  obtain ⟨y,hy,uy⟩ := n
  obtain ⟨_,D,d,finite,q⟩ := (k y).mp hy
  obtain ⟨E,e,o'⟩ := finite_add finite V
  have sub : M.sub E G := fun z hz => ((o' _).mp hz).elim (d _) fun z' => z'.symm ▸ v
  have more (z) (iz : M.mem z I) (zb : L.lt z b) :
      ∃ T, M.mem T E ∧ M.mem z T := by
    by_cases zy : L.lt z y
    · obtain ⟨T,n',z'⟩ := q _ iz zy
      exact ⟨T,(o' _).mpr (.inl n'),z'⟩
    · have m' := ((s _).mp iz).1
      exact ⟨V,(o' _).mpr (.inr rfl),(j _).mpr ⟨iz,p _ m' (into_gap l m' uy zy) zb⟩⟩
  have cb : L.lt c b := by
    by_cases cb : L.lt c b
    · exact cb
    have g : M.mem b C := (k b).mpr ⟨(s _).mpr ⟨hb,.inr (weak_strict l (upper _ start) xb),
      to_left l hb hc cb⟩,E,sub,e,more⟩
    exact (not_back l xb (upper b g)).elim
  exact ⟨E,sub,e,fun z iz => more _ iz (weak_strict l ((s _).mp iz).2.2 cb)⟩

end IU13B.ModelBT.Line.Intervals
