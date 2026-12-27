import Product874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F

def Contains (M : Sets.{u}) (C I n U w : M.obj) : Prop :=
  ∀ z, M.Map z I C → same M I z w n → M.mem z U
def OpenEvent (M : Sets.{u}) (C I U : M.obj) : Prop :=
  ∀ z, M.mem z U → M.Map z I C ∧ ∃ n, M.mem n M.omega ∧
    ∀ w, M.Map w I C → same M I z w n → M.mem w U
def Level (M : Sets.{u}) (C I U n B W : M.obj) : Prop :=
  (∃ E, maps M n M.two E ∧ maps M I E W) ∧
  ∀ w, M.mem w B ↔ M.mem w W ∧ Contains M C I n U w
def Budget (M : Sets.{u}) (C I U k : M.obj) : Prop :=
  ∀ n, M.mem n M.omega → ∃ E F A, maps M n M.two E ∧ maps M I E F ∧
    (∀ p, M.mem p A ↔ ∃ w t, M.mem w F ∧ M.Map t k M.two ∧
      Contains M C I n U w ∧ p = M.ordered w t) ∧ M.AtMost A F

namespace ZF
variable (z : ZF M) {C I n E F Z w x y a b : M.obj}
include z
theorem succ_mem (x y : M.obj) : M.mem x (M.succ y) ↔ M.mem x y ∨ x = y := by
  rw [Sets.succ,z.union_spec]
  constructor
  · rintro ⟨u,hu,hx⟩
    rcases (z.pair_spec _ _ _).mp hu with rfl|rfl
    · exact .inl hx
    · exact .inr (((z.pair_spec _ _ _).mp hx).elim id id)
  · rintro (h|rfl)
    · exact ⟨_,(z.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨_,(z.pair_spec _ _ _).mpr (.inr rfl),(z.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem internal_induction {r : M.obj → Prop}
    (hr : ∃ A, ∀ x, M.mem x A ↔ M.mem x M.omega ∧ r x)
    (h0 : r M.empty)
    (hs : ∀ x, M.mem x M.omega → r x → r (M.succ x)) :
    ∀ n, M.mem n M.omega → r n := by
  obtain ⟨A,hA⟩ := hr
  have hi : M.inductiveSet A := by
    refine ⟨(hA _).mpr ⟨z.infinity.1.1,h0⟩,?_⟩
    intro x hx
    obtain ⟨hn,ht⟩ := (hA x).mp hx
    exact (hA _).mpr ⟨z.infinity.1.2 _ hn,hs x hn ht⟩
  exact fun t ht => ((hA _).mp (z.infinity.2 A hi _ ht)).2

theorem omega_trans : M.isTrans M.omega := by
  apply z.internal_induction (r := fun x => M.sub x M.omega)
  · obtain ⟨A,h⟩ := z.separation (.all (.imp (.mem 0 1) (.mem 0 2))) (fun _ => M.omega) M.omega
    simp only [allH,impH,memH,push] at h
    exact ⟨A,h⟩
  · exact fun x h => False.elim (z.empty_spec x h)
  · intro x hx r y hy
    rcases (z.succ_mem _ _).mp hy with h | rfl
    · exact r _ h
    · exact hx

def sameF (I n x y : Nat) : Formula :=
  .all (.imp (.mem 0 (I+1)) (.all (.imp (.mem 0 (n+2))
    (ex (ex (ex (both (graphF (x+5) 4 2)
      (both (graphF (y+5) 4 1) (both (graphF 2 3 0) (graphF 1 3 0))))))))))

theorem sameH (hc : maps M M.omega M.two C) (hn : M.mem n M.omega)
    (he : maps M n M.two E) (hx : M.Map x I C) (hy : M.Map y I E) :
    (∀ i, M.mem i I → ∀ j, M.mem j n →
      ∃ s t v, M.atPair x i s ∧ M.atPair y i t ∧ M.atPair s j v ∧ M.atPair t j v) ↔
      same M I x y n := by
  constructor
  · intro h i hi j hj
    obtain ⟨s,t,v,hs,ht,hv,hw⟩ := h i hi j hj
    have sx := (hc _).mp (hx.2 _ hi).1
    have ty := (he _).mp (hy.2 _ hi).1
    rw [z.app_eq hx hs] at sx ⊢
    rw [z.app_eq hy ht] at ty ⊢
    exact (z.app_eq sx hv).trans (z.app_eq ty hw).symm
  · intro h i hi j hj
    have sx := (hc _).mp (hx.2 _ hi).1
    have ty := (he _).mp (hy.2 _ hi).1
    exact ⟨_,_,_,(hx.2 _ hi).2,(hy.2 _ hi).2,(sx.2 _ (z.omega_trans _ hn _ hj)).2,
      (z.graph_iff ty hj).mpr (h _ hi _ hj).symm⟩

theorem level_exists (hc : maps M M.omega M.two C) (I U : M.obj) (hn : M.mem n M.omega) :
    ∃ B W, Level M C I U n B W := by
  obtain ⟨D,hd⟩ := z.maps_exists n M.two
  obtain ⟨W,hw⟩ := z.maps_exists I D
  obtain ⟨Z,hz⟩ := z.maps_exists I C
  let p := Formula.all (.imp (.mem 0 2) (.imp (sameF 3 4 0 1) (.mem 0 5)))
  obtain ⟨B,h⟩ := z.separation p
    (push Z (push I (push n (fun _ => U)))) W
  simp only [p,sameF,allH,impH,exH,bothH,graphH z,memH,push] at h
  refine ⟨B,W,⟨D,hd,hw⟩,fun v => ?_⟩
  rw [h]
  apply and_congr_right
  intro hv
  apply forall_congr'
  intro s
  rw [hz s]
  apply forall_congr'
  intro hs
  rw [z.sameH hc hn hd hs ((hw _).mp hv)]

theorem maps_unique {T U V W : M.obj} (h : maps M T U V) (h' : maps M T U W) :
    V = W := z.ext _ _ fun i => (h i).trans (h' i).symm

theorem dyadic_bound (hc : maps M M.omega M.two C) (I U k : M.obj) :
    Budget M C I U k ↔
    ∀ n, M.mem n M.omega → ∀ B W K A,
      Level M C I U n B W → maps M k M.two K → product M B K A → M.AtMost A W := by
  constructor
  · intro h n hn B W K A hb hk ha
    obtain ⟨D,F,R,hd,hf,hr,hk'⟩ := h n hn
    obtain ⟨⟨D',hd',hw⟩,hb'⟩ := hb
    have := z.maps_unique hd hd'; subst D'
    have := z.maps_unique hf hw; subst W
    have hAR : A = R := by
      apply z.ext
      intro p
      rw [ha,hr]
      constructor
      · rintro ⟨w,t,h1,h2,h3⟩
        exact ⟨w,t,((hb' w).mp h1).1,(hk _).mp h2,((hb' w).mp h1).2,h3⟩
      · rintro ⟨w,t,h1,h2,h3,h4⟩
        exact ⟨w,t,(hb' w).mpr ⟨h1,h3⟩,(hk _).mpr h2,h4⟩
    rw [hAR]; exact hk'
  · intro h n hn
    obtain ⟨B,W,hb⟩ := z.level_exists hc I U hn
    obtain ⟨K,hk⟩ := z.maps_exists k M.two
    obtain ⟨A,ha⟩ := z.prod_exists B K
    obtain ⟨E,he,hw⟩ := hb.1
    refine ⟨E,W,A,he,hw,fun p => ?_,h _ hn _ _ _ _ hb hk ha⟩
    rw [ha]
    constructor
    · rintro ⟨w,t,h1,h2,h3⟩
      exact ⟨w,t,((hb.2 w).mp h1).1,(hk _).mp h2,((hb.2 w).mp h1).2,h3⟩
    · rintro ⟨w,t,h1,h2,h3,h4⟩
      exact ⟨w,t,(hb.2 w).mpr ⟨h1,h3⟩,(hk _).mpr h2,h4⟩
end ZF
#print axioms ZF.dyadic_bound
end IU874
