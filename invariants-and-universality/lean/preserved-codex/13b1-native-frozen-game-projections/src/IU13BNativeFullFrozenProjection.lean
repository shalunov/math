import IU13BNativeFrozenBinaryPairs
import IU13BNativePackedTreeInclusion
import LoomPack

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B2.Dyadic.InternalTree.Loom IU13B2.Dyadic.StemCode
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

private theorem ordered_old {v : M.obj} {a b : E.obj}
    (h : e.j v = E.ordered a b) : ∃ a₀ b₀, e.j a₀ = a ∧ e.j b₀ = b := by
  have first : E.mem (E.singleton a) (e.j v) :=
    h.symm ▸ (E.laws.pair_spec _ _ _).mpr (.inl rfl)
  have second : E.mem (E.pair a b) (e.j v) :=
    h.symm ▸ (E.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨p,_,ep⟩ := (e.members _ _).mp first
  obtain ⟨q,_,eq⟩ := (e.members _ _).mp second
  obtain ⟨a₀,_,aa⟩ := (e.members p a).mp (ep.symm ▸ (E.laws.pair_spec a a a).mpr (.inl rfl))
  obtain ⟨b₀,_,bb⟩ := (e.members q b).mp (eq.symm ▸ (E.laws.pair_spec a b b).mpr (.inr rfl))
  exact ⟨a₀,b₀,aa,bb⟩

private theorem raw_shapes {C : M.obj} {n p g u : E.obj}
    (h : E.mem (E.ordered (E.ordered n (E.ordered p g)) (E.ordered n (E.ordered p u))) (e.j C)) :
    ∃ n₀ p₀ g₀ u₀, e.j n₀ = n ∧ e.j p₀ = p ∧ e.j g₀ = g ∧ e.j u₀ = u ∧
      M.mem (M.ordered (M.ordered n₀ (M.ordered p₀ g₀)) (M.ordered n₀ (M.ordered p₀ u₀))) C := by
  obtain ⟨v,hv,ev⟩ := (e.members _ _).mp h
  obtain ⟨r,s,rr,ss⟩ := ordered_old e ev
  obtain ⟨n₀,v₀,nn,vv⟩ := ordered_old e rr
  obtain ⟨p₀,g₀,pp,gg⟩ := ordered_old e vv
  obtain ⟨_,u₁,_,uu₁⟩ := ordered_old e ss
  obtain ⟨_,u₀,_,uu⟩ := ordered_old e uu₁
  refine ⟨n₀,p₀,g₀,u₀,nn,pp,gg,uu,?_⟩
  apply (e.mem _ _).mp
  rw [e.ordered,e.ordered,e.ordered,e.ordered,e.ordered,nn,pp,gg,uu,←ev]
  exact (e.mem _ _).mpr hv

/-- An alternative check-image theorem which does not need the original
constructor's internal factorization retained in a downstream packet. -/
theorem packedGameTree_check_any {π C T : M.obj} (h : PackedGameTree M π C T) :
    PackedGameTree E (e.j π) (e.j C) (e.j T) := by
  intro b
  constructor
  · intro hb
    obtain ⟨v,vh,rfl⟩ := (e.members _ _).mp hb
    obtain ⟨n,l,r,z,u,p,g,rfl,hn,ls,rs,zs,win,cd⟩ := (h _).mp vh
    refine ⟨e.j n,e.j l,e.j r,e.j z,e.j u,e.j p,e.j g,
      (by simp only [PackNode,e.ordered]),e.natural ▸ (e.mem _ _).mpr hn,
      sub_image e ls,sub_image e rs,sub_image e zs,?_,
      (by simpa only [e.ordered] using (e.mem _ _).mpr cd)⟩
    unfold InputWindow RowWindow at *
    have mk (i x : M.obj) (e₀ : ∀ j k, M.mem j n → M.mem k n →
        Address M π i j k → (M.mem j x ↔ M.mem k u)) :
        ∀ j k, E.mem j (e.j n) → E.mem k (e.j n) →
          Address E (e.j π) (e.j i) j k → (E.mem j (e.j x) ↔ E.mem k (e.j u)) := by
      intro j k jn kn ad
      obtain ⟨j,jw,rfl⟩ := (e.members _ _).mp jn
      obtain ⟨k,kw,rfl⟩ := (e.members _ _).mp kn
      rw [address_iff,←e.ordered,e.graph] at ad
      exact (e.mem _ _).trans ((e₀ _ _ jw kw (address_iff.mpr ad)).trans (e.mem _ _).symm)
    have one : e.j M.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
    have two : e.j M.two = E.two := (e.succ _).trans (congrArg E.succ one)
    rw [←e.zero,←one,←two]
    exact ⟨mk _ _ win.1,mk _ _ win.2.1,mk _ _ win.2.2⟩
  · rintro ⟨n,l,r,z,u,p,g,rfl,hn,ls,rs,zs,win,cd⟩
    obtain ⟨n₀,p₀,g₀,u₀,rfl,rfl,rfl,rfl,cv⟩ := raw_shapes e cd
    obtain ⟨l₀,ls₀,_,rfl⟩ := inclusion_finite_old e ls (finite_of_le (sub_bound ls) hn)
    obtain ⟨r₀,rs₀,_,rfl⟩ := inclusion_finite_old e rs (finite_of_le (sub_bound rs) hn)
    obtain ⟨z₀,zs₀,_,rfl⟩ := inclusion_finite_old e zs (finite_of_le (sub_bound zs) hn)
    have nw := (e.mem _ _).mp (e.natural.symm ▸ hn)
    have one : e.j M.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
    have two : e.j M.two = E.two := (e.succ _).trans (congrArg E.succ one)
    have mk (i a : M.obj) (no : ∀ j k, E.mem j (e.j n₀) → E.mem k (e.j n₀) →
        Address E (e.j π) (e.j i) j k → (E.mem j (e.j a) ↔ E.mem k (e.j u₀))) :
        RowWindow M π i n₀ a u₀ := by
      intro j k jn kn ad
      have ad' : Address E (e.j π) (e.j i) (e.j j) (e.j k) := by
        rw [address_iff,←e.ordered,e.graph]
        exact address_iff.mp ad
      exact (e.mem _ _).symm.trans ((no _ _ ((e.mem _ _).mpr jn) ((e.mem _ _).mpr kn) ad').trans
        (e.mem _ _))
    unfold InputWindow RowWindow at win
    rw [←e.zero,←one,←two] at win
    have home := (h _).mpr ⟨n₀,l₀,r₀,z₀,u₀,p₀,g₀,rfl,nw,ls₀,rs₀,zs₀,
      ⟨mk _ _ win.1,mk _ _ win.2.1,mk _ _ win.2.2⟩,cv⟩
    simpa only [PackNode,e.ordered] using (e.mem _ _).mpr home

theorem freeze_actual_packed_payoff {π κ : M.obj} {P : M.obj → M.obj → Prop}
    (grid : Grid M π) (h : IU13B1.Skipped.Two M P) (bound : M.sub M.omegaOne κ) :
    ∃ F : FrozenGameProgram M, ∃ U, PackedGameTree M π F.tree U ∧
      (∀ l r, real M l → real M r → (P l r ↔ PackedGameBranch M κ U l r)) ∧
      (∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
        ∀ l r, ((F.image e).eval l r ↔ PackedGameBranch E (e.j κ) (e.j U) l r)) := by
  obtain ⟨A,I,v,B,D,L,K,x,C,g,f⟩ := frozen_game_tree_of_two grid h bound
  obtain ⟨U,t⟩ := exists_packedGameTree M π C
  refine ⟨⟨π,M.succ M.two,A,I,v,B,D,L,K,x,C⟩,U,t,?_,?_⟩
  · intro l r lr rr
    exact (g _ _ lr rr).trans (packedGameBranch_iff grid t).symm
  · intro E e b l r
    exact (f E e b l r).trans (packedGameBranch_iff (grid_up grid e)
      (packedGameTree_check_any e t)).symm

end IU13B1.NativeProjection
