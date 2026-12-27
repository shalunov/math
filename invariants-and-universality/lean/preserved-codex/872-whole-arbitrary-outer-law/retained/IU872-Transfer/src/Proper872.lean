import Statement872

/-!
Nondegeneracy of the intrinsic test in the structure itself. In particular
no measure-existence or regularity assumption is used for these facts.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I n K f X Y k y g A B W : V}

include h

theorem zero_bit : M.E M.zero M.two :=
  h.succ.mpr (.inl (h.succ.mpr (.inr rfl)))

theorem one_bit : M.E (M.succ M.zero) M.two := h.succ.mpr (.inr rfl)

theorem const_fun (X : V) (hy : M.E y Y) : ∃ g, M.IsFun g X Y ∧ ∀ x, M.E x X → M.App g x y := by
  obtain ⟨g,fg,e⟩ := h.function X Y (fun _ v => v = y) (by zf_form)
    (fun _ _ => ⟨y,hy,rfl,fun _ _ ht => ht⟩)
  exact ⟨g,fg,fun x hx => (e _ _).mpr ⟨hx,hy,rfl⟩⟩

/-- Every internally finite assignment under consideration extends to
a whole array. The default bit is zero. -/
theorem extend_cell (hn : M.E n M.N) (hk : M.Cells I n K) (ff : M.IsFun f K M.two) :
    ∃ z, M.E z (h.space I h.tape) ∧ M.Matches f z := by
  let bit := fun i j v => M.App f (M.op i j) v ∨
    (¬ M.E (M.op i j) K ∧ v = M.zero)
  have row (i) : ∃ t, M.E t h.tape ∧ (∀ j v, M.App f (M.op i j) v → M.App t j v) ∧
      (∀ j, M.E j M.N → ∀ v, M.App t j v ↔ bit i j v) := by
    have tot : ∀ j, M.E j M.N → ∃ v, M.E v M.two ∧ bit i j v ∧
        ∀ w, M.E w M.two → bit i j w → w = v := by
      intro j _
      by_cases e : M.E (M.op i j) K
      · obtain ⟨v,hv,x,u⟩ := ff.2 _ e
        exact ⟨v,hv,.inl x,fun _ _ t => u _ (t.resolve_right fun v => v.1 e)⟩
      · exact ⟨M.zero,h.zero_bit,.inr ⟨e,rfl⟩,fun _ _ t =>
          (t.resolve_left fun x => e (h.app_mem ff x).1).2⟩
    obtain ⟨t,ft,r⟩ := h.function M.N M.two (bit i) (by unfold bit; zf_form) tot
    refine ⟨t,h.space_iff.mpr ft,?_,?_⟩
    · intro j v a
      obtain ⟨i',j',_,_,hj,e⟩ := (hk _).mp (h.app_mem ff a).1
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
      exact (r _ _).mpr ⟨(h.nat_props hn).1 _ hj,(h.app_mem ff a).2,.inl a⟩
    · intro j hj v
      rw [r]
      refine ⟨fun a => a.2.2,fun a => ⟨hj,?_,a⟩⟩
      rcases a with a|⟨_,rfl⟩
      · exact (h.app_mem ff a).2
      · exact h.zero_bit
  let p := fun i t => ∀ j, M.E j M.N → ∀ v, M.App t j v ↔ bit i j v
  have tot : ∀ i, M.E i I → ∃ t, M.E t h.tape ∧ p i t ∧ ∀ s, M.E s h.tape → p i s → s = t := by
    intro i _
    obtain ⟨t,ht,_,e⟩ := row i
    exact ⟨t,ht,e,fun s hs e' => h.fun_ext (h.space_iff.mp hs) (h.space_iff.mp ht)
      fun j hj v a => (e j hj v).mpr ((e' j hj v).mp a)⟩
  obtain ⟨z,fz,d⟩ := h.function I h.tape p (by unfold p bit; zf_form) tot
  refine ⟨z,h.space_iff.mpr fz,fun i j v hv => ?_⟩
  obtain ⟨i',j',hi,_,_,e⟩ := (hk _).mp (h.app_mem ff hv).1
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨t,ht,tm,c⟩ := row i
  exact ⟨t,(d i t).mpr ⟨hi,ht,c⟩,tm _ _ hv⟩

theorem empty_cover (I k : V) : M.CostCover I (h.space I h.tape) k M.zero := by
  refine ⟨⟨fun _ t => (h.empty t).elim,fun _ t => (h.empty t).elim⟩,h.cheap_iff.mpr ?_⟩
  intro n hn K hk B hb
  have no (f) (e : M.E f B) : False := by
    obtain ⟨ff,c⟩ := (hb _).mp e
    obtain ⟨z,hz,m⟩ := h.extend_cell hn hk (h.space_iff.mp ff)
    exact h.empty (c z hz m)
  refine ⟨M.zero,⟨⟨fun _ e => (h.empty e).elim,?_⟩,fun _ _ _ e => (h.empty e).elim⟩⟩
  intro x hx
  obtain ⟨_,_,_,e,_⟩ := h.prod_iff.mp hx
  exact (no _ e).elim

theorem full_too_large (I R O : V) (cover : M.Sub R O) :
    ¬ M.Cheap I R (M.succ M.zero) O := by
  intro c
  obtain ⟨K,hk⟩ := h.cells_exist I M.zero
  obtain ⟨B,b⟩ := h.inside_exists (h.space K M.two) R O
  obtain ⟨g,fg,inj⟩ := h.cheap_iff.mp c _ h.ind.1 K hk B b
  have empty (x) (hx : M.E x K) : False := by
    obtain ⟨_,_,_,e,_⟩ := (hk x).mp hx
    exact h.empty e
  obtain ⟨f,ff,_⟩ := h.const_fun K h.zero_bit
  have fb := (b f).mpr ⟨h.space_iff.mpr ff,fun _ hz _ => cover _ hz⟩
  obtain ⟨p,pf,u⟩ := h.const_fun (M.succ M.zero) h.zero_bit
  obtain ⟨q,qf,v⟩ := h.const_fun (M.succ M.zero) h.one_bit
  obtain ⟨x,hx,gx,_⟩ := fg.2 _ (h.op_mem.mpr ⟨h.space_iff.mpr pf,fb⟩)
  obtain ⟨y,hy,gy,_⟩ := fg.2 _ (h.op_mem.mpr ⟨h.space_iff.mpr qf,fb⟩)
  obtain rfl := h.fun_ext (h.space_iff.mp hx) (h.space_iff.mp hy) fun k e => (empty k e).elim
  have pq := (h.op_inj.mp (inj _ _ _ gx gy)).1
  have z : M.E M.zero (M.succ M.zero) := h.succ.mpr (.inr rfl)
  have w := u _ z
  rw [pq] at w
  exact h.succ_ne_zero (h.app_unique qf (v _ z) w)

theorem law_unit (l : M.LawCode I (h.space I h.tape) g Y W)
    (fg : M.IsFun g (h.space I h.tape) Y) : M.E Y W := by
  refine (l _).mpr ⟨fun _ a => a,fun k _ => ⟨M.zero,h.empty_cover I k,?_⟩⟩
  intro z hz
  obtain ⟨y,hy,a,_⟩ := fg.2 z hz
  exact .inl ⟨y,a,hy⟩

theorem law_proper (l : M.LawCode I X g Y W) (ha : M.E A W) : ∃ x, M.E x A := by
  apply Classical.byContradiction
  intro e
  obtain ⟨O,⟨_,c⟩,t⟩ := ((l _).mp ha).2 _ (h.ind.2 _ h.ind.1)
  exact h.full_too_large I X O (fun z hz =>
    (t z hz).resolve_left (fun ⟨x,_,a⟩ => e ⟨x,a⟩)) c

omit h in
theorem law_mono (l : M.LawCode I X g Y W) (hb : M.Sub B Y) (ab : M.Sub A B) (ha : M.E A W) :
    M.E B W := by
  refine (l _).mpr ⟨hb,fun k hk => ?_⟩
  obtain ⟨O,c,t⟩ := ((l _).mp ha).2 k hk
  exact ⟨O,c,fun z hz => (t z hz).imp_left fun ⟨d,gd,e⟩ => ⟨d,gd,ab d e⟩⟩

namespace ArrayData
variable {h} {D q a : V} (A : h.ArrayData D q I a)
theorem proper : M.E (h.space I D) A.law ∧ ¬ M.E M.zero A.law :=
  ⟨h.law_unit A.full A.draws,fun e =>
    (h.law_proper A.full e).elim fun _ m => h.empty m⟩

/-- The two remaining filter axioms, stated on actual internal events. -/
def Meet := ∀ x y, M.E x A.law → M.E y A.law →
  ∃ z, M.E z A.law ∧ ∀ d, M.E d z ↔ M.E d x ∧ M.E d y

def ZeroOne := ∀ x, M.Sub x (h.space I D) → M.E x A.law ∨
  ∃ y, M.E y A.law ∧ ∀ d, M.E d y ↔ M.E d (h.space I D) ∧ ¬ M.E d x

theorem ultra_iff : M.Ultra (h.space I D) A.law ↔ A.Meet ∧ A.ZeroOne := by
  refine ⟨fun u => ⟨u.meet,u.decide⟩,fun s => ?_⟩
  exact ⟨fun x e => ((A.full x).mp e).1,A.proper.1,fun _ e => h.law_proper A.full e,
    s.1,fun _ _ => law_mono A.full,s.2⟩
end ArrayData
end IU872.ZF.Ops.Model
