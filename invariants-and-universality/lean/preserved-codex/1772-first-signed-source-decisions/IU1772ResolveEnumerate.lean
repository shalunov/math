import IU1772ResolveLexical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem ordinal_step (o : OrdinalSet t) (hx : x ∈ t) (ex : ∃ y ∈ t, x ∈ y) :
    ∃ s ∈ t, Step x s := by
  obtain ⟨s,⟨st,xs,least⟩,_⟩ := o.least ex
  refine ⟨s,st,xs,fun _ k => o.2.1 _ st _ xs _ k,?_⟩
  intro y ys
  exact (o.2.2 _ (o.1 _ st _ ys) _ hx).imp_right (fun r => r.resolve_right (least _ ys))

theorem enum_full (W : Space M) (h : Hyp M D L) (hn : Indexed M n) (reg : Regular M n)
    (dn : D ∈ n) (hi : i ∈ D) (ht : Indexed M t) (nt : Next M n t)
    (fm : f ∈ M) (go : Governed t (prod t n) f (TakeNext M (prod t n))) :
    ∀ x ∈ t, ∀ k ∈ n, ∃ j ∈ t, pair j (pair x k) ∈ f := by
  have ot := nt.2.1.1
  have rt := successor_regular W h hn reg dn hi ht nt
  intro x hx k hk
  obtain ⟨s,st,xs⟩ := larger W h.index (ot.1 _ nt.1 _ dn) hi ht.1 rt hx
  have sm := W.down ht.1 st
  by_contra! bad
  have small : f ⊆ prod t (prod s n) := by
    intro b m
    obtain ⟨j,jt,z,za,rfl⟩ := mem_prod.mp (go.1.1 m)
    obtain ⟨y,yt,w,wn,rfl⟩ := mem_prod.mp za
    refine pair_mem_prod.mpr ⟨jt,pair_mem_prod.mpr ⟨?_,wn⟩⟩
    rcases ot.2.2 _ yt _ hx with r|r|r
    · exact ot.2.1 _ st _ xs _ r
    · exact r.symm ▸ xs
    have le : Lex M (pair x k) (pair y w) :=
      (cmp_iff (W.down ht.1 hx) (W.down hn.1 hk) (W.down ht.1 yt)
        (W.down hn.1 wn)).mpr (.inl r)
    obtain ⟨i,l,e⟩ := ordered_index go m (pair_mem_prod.mpr ⟨hx,hk⟩) le
    exact (bad _ (ot.1 _ jt _ l) e).elim
  have into : Below M t (prod s n) := ⟨f,fm,⟨small,go.1.2⟩,(enum_inj ot go).2⟩
  have tosq := times W sm hn.1 hn.1 hn.1 (previous W ht.1 nt st)
    (identity_below W hn.1 (fun _ m => m))
  exact nt.2.1.2 _ nt.1 (compose_injections W ht.1 (W.prod hn.1 hn.1) hn.1
    (compose_injections W ht.1 (W.prod sm hn.1) (W.prod hn.1 hn.1) into tosq)
    (square W h hn reg dn hi))

theorem enum_order (W : Space M) (ht : t ∈ M) (ot : OrdinalSet t)
    (hn : n ∈ M) (on' : OrdinalSet n)
    (go : Governed t (prod t n) f (TakeNext M (prod t n))) :
    Increasing M t (prod t n) f := by
  have inj := enum_inj ot go
  have lt {i j a b} (p : pair i a ∈ f) (q : pair j b ∈ f)
      (l : Lex M a b) : i ∈ j := by
    obtain ⟨d,k,e⟩ := ordered_index go q (pair_mem_prod.mp (go.1.1 p)).2 l
    exact inj.2 _ _ _ e p ▸ k
  intro i _ j _ a am b bm p q
  refine ⟨?_,lt p q⟩
  intro ij
  obtain ⟨x,hx,k,hk,rfl⟩ := mem_prod.mp am
  obtain ⟨y,hy,l,hl,rfl⟩ := mem_prod.mp bm
  have xm := W.down ht hx
  have ym := W.down ht hy
  have km := W.down hn hk
  have lm := W.down hn hl
  apply (cmp_iff xm km ym lm).mpr
  have no (r : y ∈ x ∨ (y = x ∧ l ∈ k)) : False :=
    mem_asymm ij (lt q p ((cmp_iff ym lm xm km).mpr r))
  rcases ot.2.2 _ hx _ hy with e|e|e
  · exact .inl e
  · rcases on'.2.2 _ hk _ hl with w|w|w
    · exact .inr ⟨e,w⟩
    · subst x
      subst k
      have eq := inj.2 _ _ _ p q
      subst i
      exact (mem_asymm ij ij).elim
    exact (no (.inr ⟨e.symm,w⟩)).elim
  exact (no (.inl e)).elim

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
