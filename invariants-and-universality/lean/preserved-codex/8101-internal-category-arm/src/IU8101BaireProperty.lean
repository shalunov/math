import IU8101Local

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}

theorem BP.inter (u : B.BP P) (v : B.BP Q) : B.BP (fun x => P x ∧ Q x) := by
  intro a
  obtain ⟨b,h,s⟩ := u a
  obtain ⟨c,k,t⟩ := v b
  refine ⟨c,k.trans h,?_⟩
  rcases s with s|s
  · rcases t with t|t
    · left
      apply (Small.union (s.restrict k) t).mono
      intro x _ l
      by_cases z : P x
      · exact .inr ⟨l.1,fun q => l.2 ⟨z,q⟩⟩
      exact .inl ⟨l.1,z⟩
    exact .inr (t.mono (B.ref_self _) (fun _ _ w r => w r.2))
  exact .inr (s.mono k (fun _ _ w r => w r.1))

variable {F : N M → M.obj → Prop}
theorem avoid_union (p : B.Valid) (ad : AD M)
    (d : IU8111DC.FamilyD F) (h : ∀ i, B.BP (F i))
    (v : ¬ ∃ a, B.Ref a b ∧ ∃ i, B.Local a (F i)) :
    B.Local b (fun x => ¬ ∃ i, F i x) := by
  have l (i) : B.Local b (fun x => ¬ F i x) :=
    ((h i).negative p ad (fun x => d (Num.const i) x)).mpr (fun ⟨a,t,k⟩ => v ⟨a,t,i,k⟩)
  have e : IU8111DC.FamilyD (M:=M) (fun i x => B.Ball b x ∧ ¬¬ F i x) :=
    fun n x => (B.ballD (Num.const b) x).and (d n x).neg.neg
  apply (small_countable ad e l).mono
  intro x _ u
  obtain ⟨i,g⟩ := not_not.mp u.2
  exact ⟨i,u.1,not_not.mpr g⟩

theorem bp_union (p : B.Valid) (ad : AD M)
    (d : IU8111DC.FamilyD F) (h : ∀ i, B.BP (F i)) : B.BP (fun x => ∃ i, F i x) := by
  intro a
  by_cases e : ∃ b, B.Ref b a ∧ ∃ i, B.Local b (F i)
  · obtain ⟨b,k,i,l⟩ := e
    exact ⟨b,k,.inl (l.mono (B.ref_self _) fun _ _ u => ⟨i,u⟩)⟩
  exact ⟨a,B.ref_self _,.inr (avoid_union p ad d h e)⟩

theorem local_union (p : B.Valid) (ad : AD M) (d : IU8111DC.FamilyD F)
    (h : ∀ i, B.BP (F i)) :
    B.Local b (fun x => ∃ i, F i x) ↔
      ∀ a, B.Ref a b → ∃ c, B.Ref c a ∧ ∃ i, B.Local c (F i) := by
  constructor
  · intro k a v
    exact byContradiction fun w => (k.restrict v).disjoint p (avoid_union p ad d h w)
  intro v
  apply local_of_dense p ad (fun x => D.exN (d (Num.norm (V.last _)) x.up))
  intro a l
  obtain ⟨c,t,i,k⟩ := v a l
  exact ⟨c,t,k.mono (B.ref_self _) fun _ _ u => ⟨i,u⟩⟩

theorem Open.local_iff (o : B.Open P) (p : B.Valid) (ad : AD M)
    (d : Definable (M:=M) P) :
    B.Local b P ↔ ∀ a, B.Ref a b → ∃ x, M.mem x B.Y ∧ B.Ball a x ∧ P x := by
  constructor
  · intro h a l
    apply byContradiction
    intro u
    apply p.baire a
    exact Small.mono (h.restrict l) (fun x hx z => ⟨z,fun v => u ⟨x,hx,z,v⟩⟩)
  intro u
  apply local_of_dense p ad d
  intro a v
  obtain ⟨x,hx,j⟩ := u a v
  obtain ⟨c,_,l⟩ := ((p.ball_open a).inter o p).basis p hx j
  exact ⟨c,fun y hy t => (l y hy t).1,small_empty _ (fun y hy t => t.2 (l y hy t.1).2)⟩

theorem bpD (B : ProductSpace M) {P : Γ → M.obj → Prop}
    (d : D A.up.up.up.up (fun z => P z.1.1.1.1 z.2)) : D A (fun a => B.BP (P a)) := by
  unfold BP
  apply D.allN
  apply D.exN
  apply D.and (B.refD (Num.norm (V.last _)) (Num.norm (V.last _).up))
  apply D.or
  · exact B.localD (A:=A.up.up) (P:=fun z => P z.1.1) (Num.norm (V.last _)) d
  exact B.localD (A:=A.up.up) (P:=fun z x => ¬ P z.1.1 x) (Num.norm (V.last _)) d.neg

theorem borel_induction (B : ProductSpace M) {L : M.obj → Prop} (d : D (base M) L)
    (eq : ∀ U V, L U → (∀ x, M.mem x B.Y → (M.mem x V ↔ M.mem x U)) → L V)
    (op : ∀ U, B.Open (fun x => M.mem x U) → L U)
    (neg : ∀ U H, L U → (∀ x, M.mem x B.Y → (M.mem x H ↔ ¬ M.mem x U)) → L H)
    (inter : ∀ U H K, L U → L H →
      (∀ x, M.mem x B.Y → (M.mem x K ↔ M.mem x U ∧ M.mem x H)) → L K)
    (un : ∀ G H, (∀ n : N M, L (read M G n.v)) →
      (∀ x, M.mem x B.Y → (M.mem x H ↔ ∃ n : N M, M.mem x (read M G n.v))) → L H)
    {U : M.obj} (h : B.chart.Borel (B.chart.test U)) : L U := by
  obtain ⟨W,w⟩ := sep (M.power B.Y) d
  have f (u) (e : B.chart.Has W u) : L u := ((w _).mp e.2).2
  have g (u) (a : M.sub u B.Y) (e : L u) : M.mem u W :=
    (w _).mpr ⟨(M.power_spec _ _).mpr a,e⟩
  have t : B.chart.Sigma W := by
    constructor
    · exact fun A a o => g _ a (op _ ((Open.equiv B (fun x => M.mem x A)).mpr o))
    · exact fun A a H u e => g _ u (neg _ _ (f _ a) (fun x hx => e ⟨x,hx⟩))
    · exact fun A H a u K r e =>
        g _ r (inter _ _ _ (f _ a) (f _ u) (fun x hx => e ⟨x,hx⟩))
    · exact fun G a H u e => g _ u (un G _ (fun n => f _ (a n)) (fun x hx => e ⟨x,hx⟩))
  obtain ⟨E,a,k⟩ := h W t
  exact eq E U (f _ a) (fun x hx => (k ⟨x,hx⟩).symm)

theorem borel_bp (p : B.Valid) (ad : AD M) {U : M.obj}
    (h : B.chart.Borel (B.chart.test U)) : B.BP (fun x => M.mem x U) := by
  apply B.borel_induction (L:=fun U => B.BP (fun x => M.mem x U)) _ _ _ _ _ _ h
  · exact B.bpD (P:=fun U x => M.mem x U) (by fd)
  · exact fun _ _ l e => l.congr (fun x hx => (e x hx).symm)
  · exact fun _ o => o.bp p
  · exact fun _ _ l e => l.neg.congr (fun x hx => (e x hx).symm)
  · exact fun _ _ _ l k e => (l.inter k).congr (fun x hx => (e x hx).symm)
  · intro G H l e
    exact (bp_union p ad (F:=fun i x => M.mem x (read M G i.v))
      (fun i x => x.mem ((V.const _).rd i.v)) l).congr (fun x hx => (e x hx).symm)
end ProductSpace
end IU8101.FO
