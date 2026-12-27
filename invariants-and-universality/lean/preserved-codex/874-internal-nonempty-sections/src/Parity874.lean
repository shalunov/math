import Double874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F
namespace ZF
variable (z : ZF M) {d i j n x y C w v : M.obj}
include z

theorem cases_nat (hi : M.mem i M.omega) :
    i = M.empty ∨ ∃ j, M.mem j M.omega ∧ M.succ j = i := by
  refine z.internal_induction (r := fun t => t = M.empty ∨
    ∃ j, M.mem j M.omega ∧ M.succ j = t) ?_ (.inl rfl)
      (fun t ht _ => .inr ⟨t,ht,rfl⟩) i hi
  let p := either (.eq 0 1) (ex (both (.mem 0 3) (sucF 0 1)))
  obtain ⟨A,h⟩ := z.separation p (push M.empty (fun _ => M.omega)) M.omega
  simp only [p,eitherH,eqH,exH,bothH,memH,sucH z,push] at h
  exact ⟨A,fun a => (h a).trans (and_congr_right fun _ =>
    or_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ => eq_comm))⟩

theorem parity (hd : doubling M d) (hn : M.mem n M.omega) :
    ∃ i, M.mem i M.omega ∧ (n = M.app d i ∨ n = M.succ (M.app d i)) := by
  refine z.internal_induction (r := fun t => ∃ i, M.mem i M.omega ∧
    (t = M.app d i ∨ t = M.succ (M.app d i))) ?_
    ⟨M.empty,z.infinity.1.1,.inl hd.2.1.symm⟩ ?_ n hn
  · let p := ex (both (.mem 0 2)
      (ex (both (graphF 4 1 0) (either (.eq 2 0) (sucF 0 2)))))
    obtain ⟨A,h⟩ := z.separation p (push M.omega (fun _ => d)) M.omega
    simp only [p,exH,bothH,memH,graphH z,eitherH,eqH,sucH z,push] at h
    refine ⟨A,fun a => (h a).trans (and_congr_right fun _ =>
      exists_congr fun b => and_congr_right fun hb => ?_)⟩
    constructor
    · rintro ⟨t,ht,h'⟩
      rw [z.app_eq hd.1 ht]; exact h'
    · exact fun g => ⟨_,(hd.1.2 _ hb).2,g⟩
  · rintro a _ ⟨b,hb,rfl|rfl⟩
    · exact ⟨b,hb,.inr rfl⟩
    · exact ⟨_,z.infinity.1.2 _ hb,.inl (hd.2.2 _ hb).symm⟩

def Separated (M : Sets.{u}) (i j a b : M.obj) : Prop :=
  (a = b → i = j) ∧ a ≠ M.succ b ∧ b ≠ M.succ a

theorem separation_double (hd : doubling M d) (hi : M.mem i M.omega) :
    ∀ j, M.mem j M.omega → Separated M i j (M.app d i) (M.app d j) := by
  refine z.internal_induction (r := fun a => ∀ b, M.mem b M.omega →
    Separated M a b (M.app d a) (M.app d b)) ?_ ?_ ?_ i hi
  · let p := Formula.all (.imp (.mem 0 2)
      (Formula.all (.imp (graphF 4 2 0)
      (Formula.all (.imp (graphF 5 2 0)
      (both (.imp (.eq 1 0) (.eq 3 2)) (both (neg (sucF 0 1)) (neg (sucF 1 0)))))))))
    obtain ⟨A,h⟩ := z.separation p (push M.omega (fun _ => d)) M.omega
    simp only [p,allH,impH,memH,graphH z,bothH,eqH,negH,sucH z,push] at h
    refine ⟨A,fun a => (h a).trans (and_congr_right fun ha =>
      forall_congr' fun b => forall_congr' fun hb => ?_)⟩
    constructor
    · exact fun g => g _ (hd.1.2 _ ha).2 _ (hd.1.2 _ hb).2
    · intro h' x hx y hy
      rw [← z.app_eq hd.1 hx,← z.app_eq hd.1 hy]; exact h'
  · intro b hb
    rw [hd.2.1]
    rcases z.cases_nat hb with rfl|⟨j',hj',rfl⟩
    · rw [hd.2.1]
      exact ⟨fun _ => rfl,Ne.symm (z.succ_ne _),Ne.symm (z.succ_ne _)⟩
    · rw [hd.2.2 _ hj']
      exact ⟨fun e => False.elim (z.succ_ne _ e.symm),Ne.symm (z.succ_ne _),
        fun e => z.succ_ne _ (z.succ_inj e)⟩
  · intro a ha ih b hb
    rw [hd.2.2 _ ha]
    rcases z.cases_nat hb with rfl|⟨c,hc,rfl⟩
    · rw [hd.2.1]
      exact ⟨fun e => False.elim (z.succ_ne _ e),
        fun e => z.succ_ne _ (z.succ_inj e),Ne.symm (z.succ_ne _)⟩
    · rw [hd.2.2 _ hc]
      obtain ⟨f,g,h⟩ := ih _ hc
      exact ⟨fun e => congrArg M.succ (f (z.succ_inj (z.succ_inj e))),
        fun e => g (z.succ_inj (z.succ_inj e)),fun e => h (z.succ_inj (z.succ_inj e))⟩

theorem join_unique (hc : maps M M.omega M.two C) (hd : doubling M d)
    (hw : join M C d x y w) (hv : join M C d x y v) : w = v := by
  apply z.mapext ((hc _).mp hw.1) ((hc _).mp hv.1)
  intro a ha
  obtain ⟨t,ht,rfl|rfl⟩ := z.parity hd ha
  · exact (hw.2 _ ht).1.trans (hv.2 _ ht).1.symm
  · exact (hw.2 _ ht).2.trans (hv.2 _ ht).2.symm
end ZF
end IU874
