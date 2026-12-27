import IntegralKernel1636

/-! A local free family meeting a nonzero multiple of every section.
Only finite words occur in the Zorn argument. -/
noncomputable section
namespace IU.Model1636.Integral
open Set
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}
    {x y : M} {u v : Word J} {s : Permits A J} {R : Action A M} {g : J → M}

def Free (R : Action A M) (g : J → M) (s : Permits A J) : Prop :=
  ∀ q : A, ⊥ < q → ∀ u, active s q u → R.cut q (eval g u) = 0 → u = 0

theorem Free.unique (h : Free R g s) (hq : ⊥ < q) (hu : active s q u) (hv : active s q v)
    (he : R.cut q (eval g u) = R.cut q (eval g v)) : u = v :=
  sub_eq_zero.mp (h q hq _ (hu.sub hv) (by rw [map_sub,map_sub,he,sub_self]))

theorem maximal_free (R : Action A M) (g : J → M) :
    ∃ s, Free R g s ∧ ∀ t, Free R g t → s ⊆ t → t ⊆ s := by
  have chain (c : Set (Permits A J)) (hc : c ⊆ {s | Free R g s})
      (h : IsChain (· ⊆ ·) c) : Free R g (⋃₀ c) := by
    intro q hq u hu he
    by_contra hn
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    obtain ⟨_,⟨s,hs,_⟩,_⟩ := hu i hi
    obtain ⟨v,hv,hv'⟩ := chain_finite ⟨s,hs⟩ h.directedOn u.support hu
    exact hn ((show Free R g v from hc hv) q hq _ hv' he)
  obtain ⟨s,hs,hmax⟩ := zorn_subset {s | Free R g s} (fun c hc h =>
    ⟨⋃₀ c,chain c hc h,fun _ hs => subset_sUnion_of_mem hs⟩)
  exact ⟨s,hs,fun _ ht h => hmax ht h⟩

theorem Free.reaches (h : Free R g s) (hm : ∀ t, Free R g t → s ⊆ t → t ⊆ s)
    (i : J) (hp : ⊥ < p) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ k : ℤ, k ≠ 0 ∧ ∃ u, active s q u ∧
      R.cut q (k • g i) = R.cut q (eval g u) := by
  by_contra hn
  have ext : Free R g (insert (i,p) s) := by
    intro q hq w hw he
    by_cases ha : active s q w
    · exact h q hq w ha he
    have hqp : q ≤ p := by
      by_contra hqp
      refine ha fun j hj => ?_
      obtain ⟨r,hr,hqr⟩ := hw j hj
      exact ⟨r,(mem_insert_iff.mp hr).resolve_left (fun e => hqp (hqr.trans_eq
        (Prod.mk.inj e).2)),hqr⟩
    have ht : active s q (w.erase i) := by
      intro j hj
      rw [Finsupp.support_erase,Finset.mem_erase] at hj
      obtain ⟨r,hr,hqr⟩ := hw j hj.2
      exact ⟨r,(mem_insert_iff.mp hr).resolve_left (fun e => hj.1 (Prod.mk.inj e).1),hqr⟩
    have hi : w i ≠ 0 := fun e => ha (by rwa [Finsupp.erase_of_notMem_support
      (Finsupp.notMem_support_iff.mpr e)] at ht)
    have hm : eval g w = eval g (w.erase i) + w i • g i := by
      rw [← eval_one,← map_add,Finsupp.erase_add_single]
    rw [hm,map_add] at he
    exact (hn ⟨q,hq,hqp,-w i,neg_ne_zero.mpr hi,w.erase i,ht,by
      rw [neg_smul,map_neg,neg_eq_iff_add_eq_zero,add_comm];exact he⟩).elim
  have hmem : (i,p) ∈ s := hm _ ext (subset_insert _ _) (mem_insert _ _)
  exact hn ⟨p,hp,le_rfl,1,one_ne_zero,_,active.single hmem 1,by rw [eval_one]⟩

def Denominators (R : Action A M) (g : J → M) (s : Permits A J) : Prop :=
  ∀ x : M, ∀ p : A, ⊥ < p → ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ k : ℤ, k ≠ 0 ∧
    ∃ u, active s q u ∧ R.cut q (k • x) = R.cut q (eval g u)

theorem Sec.denominators {G : IU1645.GroupName A lam} (h : G.abelian ⊤) :
    ∃ s, Free (action h) (gen h) s ∧ Denominators (action h) (gen h) s := by
  obtain ⟨s,hf,hm⟩ := maximal_free (action h) (gen h)
  refine ⟨s,hf,fun x p hp => ?_⟩
  obtain ⟨q,hq,hqp,i,hi⟩ := locate x hp
  obtain ⟨r,hr,hrq,k,hk,u,hu,he⟩ := hf.reaches hm i hq
  have h' : (action h).cut q x = (action h).cut q (gen h i) := hi
  refine ⟨r,hr,hrq.trans hqp,k,hk,u,hu,?_⟩
  rw [map_zsmul,(action h).eq_down hrq h',← map_zsmul]
  exact he

end IU.Model1636.Integral
