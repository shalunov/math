import CoinDensity
import CoinPositive

/-!
Closed inner approximation for a coded intersection of open sets of
tapes. With all rows present, the arithmetic coding is bijective. Work
on that full array space to choose one sequence of open remainders with
a geometric budget. The complement of the intersection, enlarged by the
union of those remainders, is open.
-/
namespace IU872.ZF
universe u
variable {V : Type u} {E : V → V → Prop}
set_option maxHeartbeats 3000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {W C k t u x f : V}

/-- With no unused rows the same full array cannot have two codes. -/
theorem coin_full_unique (ht : M.E t h.tape) (hu : M.E u h.tape)
    (hx : M.E x (h.space M.N h.tape)) (tx : h.Read M.N t x) (ux : h.Read M.N u x) :
    t = u := by
  apply h.fun_ext (h.space_iff.mp ht) (h.space_iff.mp hu)
  intro l hl v tv
  obtain ⟨i,j,e,_⟩ := h.unpair_total hl
  have hi := ((h.pairTable_spec _ _ _).mp e).1
  obtain ⟨r,_,xr,_⟩ := (h.space_iff.mp hx).2 _ hi
  exact (ux _ hi _ xr _ _ e _).mp ((tx _ hi _ xr _ _ e _).mpr tv)

private theorem inner_columns (fw : M.IsFun W M.N (M.pow h.tape))
    (opn : ∀ i U, M.E i M.N → M.App W i U → ∀ t, M.E t U →
      ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c t ∧
        ∀ u, M.E u h.tape → M.Sub c u → M.E u U) :
    ∃ C, (∀ i, M.E i M.N → ∃ A, M.SquareOpen M.N (h.space M.N h.tape) A ∧
        ∀ x, M.E x A ↔ M.App C x i) ∧
      ∀ t x, M.E t h.tape → M.E x (h.space M.N h.tape) → h.Read M.N t x →
        ∀ i U, M.E i M.N → M.App W i U → (M.App C x i ↔ M.E t U) := by
  let P := fun x i => ∀ U, M.App W i U →
    ∀ t, M.E t h.tape → h.Read M.N t x → M.E t U
  obtain ⟨C,_,ec⟩ := h.graph (h.space M.N h.tape) M.N P (by unfold P Read Enc; zf_form)
  refine ⟨C,?_,?_⟩
  · intro i hi
    obtain ⟨U,hu,iu,unique⟩ := fw.2 _ hi
    obtain ⟨A,oa,ea⟩ := h.coin_core (I := M.N) (fun _ e => e) (h.pow.mp hu) (opn _ _ hi iu)
    refine ⟨A,oa,?_⟩
    intro x
    rw [ea,ec]
    exact ⟨fun a => ⟨a.1,hi,fun _ iv => (unique _ iv).symm ▸ a.2⟩,
      fun a => ⟨a.1,a.2.2 _ iu⟩⟩
  · intro t x ht hx tx i U hi iu
    refine ⟨fun a => ((ec _ _).mp a).2.2 _ iu _ ht tx,?_⟩
    intro tu
    refine (ec _ _).mpr ⟨hx,hi,?_⟩
    intro A ia r hr rx
    obtain rfl := h.app_unique fw ia iu
    exact h.coin_full_unique ht hr hx tx rx ▸ tu

private def InnerApprox (M : Ops V) (R C k i Q : V) :=
  ∃ j, M.AddTrace k i j ∧ M.CostCover M.N R (M.succ j) Q ∧
    ∃ n, M.E n M.N ∧ ∀ x, M.E x R → M.App C x i → ¬ M.E x Q →
      ∀ y, M.E y R → TakeNear M M.N n x y → M.App C y i

private theorem inner_fo (M : Ops V) (R C k : V) :
    M.FO (fun a : V × V => InnerApprox M R C k a.1 a.2) := by
  unfold InnerApprox
  apply FO.ex
  apply FO.and
  · unfold AddTrace
    zf_form
  apply FO.and
  · exact FO.subst₂ (p := M.CostCover M.N R) (M.cost_fo M.N R) (.succ .last) (.prev .last)
  · unfold TakeNear
    zf_form

private theorem inner_available (hk : M.E k M.N)
    (opens : ∀ i, M.E i M.N → ∃ A, M.SquareOpen M.N (h.space M.N h.tape) A ∧
      ∀ x, M.E x A ↔ M.App C x i) :
    ∀ i, M.E i M.N → ∃ Q, M.SquareOpen M.N (h.space M.N h.tape) Q ∧
      InnerApprox M (h.space M.N h.tape) C k i Q := by
  intro i hi
  obtain ⟨A,oa,ea⟩ := opens _ hi
  obtain ⟨j,hj,add,_⟩ := h.add_total hk hi
  obtain ⟨n,Q,hn,cq,_,near⟩ := h.coin_approx_open (fun _ e => e) oa (h.ind.2 _ hj)
  exact ⟨Q,cq.1,j,add,cq,n,hn,fun x _ xi nq y hy xy =>
    (ea _).mp (near _ ((ea _).mpr xi) nq _ hy xy)⟩

private theorem inner_spill (hk : M.E k M.N)
    (ff : M.IsFun f M.N (M.pow (h.space M.N h.tape)))
    (each : ∀ i Q, M.App f i Q → InnerApprox M (h.space M.N h.tape) C k i Q) :
    ∃ D B, M.SquareOpen M.N (h.space M.N h.tape) D ∧
      M.CostCover M.N (h.space M.N h.tape) k B ∧
      ∀ x, M.E x D ↔ M.E x (h.space M.N h.tape) ∧
        (M.E x B ∨ ∃ i, M.E i M.N ∧ ¬ M.App C x i) := by
  have cost (i Q j) (hi : M.E i M.N) (iq : M.App f i Q) (add : M.AddTrace k i j) :
      M.CostCover M.N (h.space M.N h.tape) (M.succ j) Q := by
    obtain ⟨l,e,cap,_⟩ := each _ _ iq
    exact h.add_eq hk hi e add ▸ cap
  obtain ⟨B,cb,eb⟩ := h.costCover_countable_union (fun _ e => e) hk ff cost
  obtain ⟨D,ed⟩ := h.sep (h.space M.N h.tape)
    (fun x => M.E x B ∨ ∃ i, M.E i M.N ∧ ¬ M.App C x i) (by zf_form)
  refine ⟨D,B,⟨fun _ e => ((ed _).mp e).1,?_⟩,cb,ed⟩
  intro x xd
  obtain ⟨hx,xb|⟨i,hi,fail⟩⟩ := (ed _).mp xd
  · obtain ⟨n,K,a,hn,ck,fa,ax,inside⟩ := cb.1.2 _ xb
    exact ⟨n,K,a,hn,ck,fa,ax,fun y hy ay =>
      (ed _).mpr ⟨hy,.inl (inside _ hy ay)⟩⟩
  · obtain ⟨Q,_,iq,_⟩ := ff.2 _ hi
    obtain ⟨_,_,_,n,hn,near⟩ := each _ _ iq
    obtain ⟨K,a,ck,fa,ax,same⟩ := h.take_window (fun _ e => e) hx hn
    refine ⟨n,K,a,hn,ck,fa,ax,?_⟩
    intro y hy ay
    apply (ed _).mpr
    by_cases yq : M.E y Q
    · exact ⟨hy,.inl ((eb _).mpr ⟨i,Q,hi,iq,yq⟩)⟩
    refine ⟨hy,.inr ⟨i,hi,fun yi => fail (near _ hy yi yq _ hx ?_)⟩⟩
    intro r s hr rn sn u t yu xt v
    exact (same y hy ay r s hr rn sn t u xt yu v).symm

end Ops.Model

namespace ZFAD
variable (z : ZFAD E) {W : V}

/-- A coded intersection of open tape sets of positive outer measure
contains a closed set of positive outer measure. O is its open complement. -/
theorem prefix_inner
    (fw : z.ops.IsFun W z.ops.N (z.ops.pow z.model.tape))
    (opn : ∀ i U, E i z.ops.N → z.ops.App W i U → ∀ t, E t U →
      ∃ n c, E n z.ops.N ∧ z.ops.IsFun c n z.ops.two ∧ z.ops.Sub c t ∧
        ∀ u, E u z.model.tape → z.ops.Sub c u → E u U)
    (big : ∃ k, E k z.ops.N ∧ ∀ P, z.model.PrefixCap k z.model.tape P →
      ∃ t, E t z.model.tape ∧ (∀ i U, E i z.ops.N → z.ops.App W i U → E t U) ∧ ¬ E t P) :
    ∃ O, z.model.CoinPositive O ∧ ∀ t, E t z.model.tape → ¬ E t O →
      ∀ i U, E i z.ops.N → z.ops.App W i U → E t U := by
  have si : z.ops.Sub z.ops.N z.ops.N := fun _ e => e
  obtain ⟨k,hk,positive⟩ := big
  have hs := z.model.ind.2 _ hk
  obtain ⟨C,opens,ec⟩ := z.model.inner_columns fw opn
  obtain ⟨f,ff,each⟩ := z.dyadic_choose_opens si _
    (Ops.Model.inner_fo z.ops _ C _) (z.model.inner_available hs opens)
  obtain ⟨D,B,od,cb,ed⟩ := z.model.inner_spill hs ff each
  obtain ⟨O,co,eo⟩ := z.model.coin_lift si (z.model.coin_zero_cap od)
  refine ⟨O,⟨co.1,co.2.1,_,hs,?_⟩,?_⟩
  · intro P cp
    obtain ⟨A,ca,ea⟩ := z.model.coin_project si cp
    obtain ⟨F,cf,ef⟩ := z.model.costCover_union si hk cb ca
    obtain ⟨Q,cq,eq⟩ := z.model.coin_lift si cf
    obtain ⟨t,ht,good,nq⟩ := positive Q cq
    refine ⟨t,ht,?_,?_⟩
    · intro to'
      obtain ⟨_,x,xd,tx⟩ := (eo _).mp to'
      obtain ⟨hx,xb|⟨i,hi,fail⟩⟩ := (ed _).mp xd
      · exact nq ((eq _).mpr ⟨ht,x,(ef _).mpr (.inl xb),tx⟩)
      · obtain ⟨U,_,iu,_⟩ := fw.2 _ hi
        exact fail ((ec _ _ ht hx tx _ _ hi iu).mpr (good _ _ hi iu))
    · intro tp
      obtain ⟨x,fx,tx⟩ := z.model.read_array si ht
      have hx := z.model.space_iff.mpr fx
      have xa := (ea x).mpr ⟨hx,fun _ hu ux => z.model.coin_full_unique ht hu hx tx ux ▸ tp⟩
      exact nq ((eq _).mpr ⟨ht,x,(ef _).mpr (.inr xa),tx⟩)
  · intro t ht outside i U hi iu
    obtain ⟨x,fx,tx⟩ := z.model.read_array si ht
    have hx := z.model.space_iff.mpr fx
    apply (ec _ _ ht hx tx _ _ hi iu).mp
    exact Classical.byContradiction fun fail =>
      outside ((eo _).mpr ⟨ht,x,(ed _).mpr ⟨hx,.inr ⟨i,hi,fail⟩⟩,tx⟩)

end ZFAD
end IU872.ZF
