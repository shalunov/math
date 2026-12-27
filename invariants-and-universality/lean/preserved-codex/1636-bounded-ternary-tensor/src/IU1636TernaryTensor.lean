import TernaryBound1636

/-! §16.3.6 on the retained forcing. The tensor row here is exactly
the bounded case T₂[3]. There is no claim for unrestricted tensors. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Steps Cardinal EastonGround IU1632 IU1633 IU1633.Names IU1645
open EastonBV LockedRows
variable {A : Type} [CompleteBooleanAlgebra A] {L : Ladder} {W : Name A}

def tensorsThree (A : Type) [CompleteBooleanAlgebra A] : Problem A where
  Guest := TensorName A (Fin 2) lam
  Host := TensorName A (Fin 2) lam
  guest p T := Bounded T p
  host p T := Bounded T p
  fits p T H := T.embeds H p

theorem exact_bounded (F : Operation A (Fin 2)) {r : V → RealName A} (hr : Bijection r) :
    (tensorsThree A).Exact 1 := by
  refine Problem.ofBounds (fun p => ?_) ?_
  · obtain ⟨f,hf,h⟩ := one_cover F hr p
    exact ⟨f,fun j => (hf j).1,h⟩
  intro τ hτ b hb h
  obtain ⟨_,_,hc⟩ := h
  obtain ⟨_,_,_,i,_⟩ := hc b hb le_rfl (host F hr) (host_bounded F hr b)
  have ht : τ = 0 := by simpa using hτ
  subst τ
  exact isEmptyElim i

/-- This specific ternary host, taken as a guest, cannot embed in any
host whose first group has exponent two on the whole algebra. -/
theorem separate (F : Operation A (Fin 2)) {r : V → RealName A} (hr : Bijection r)
    {H : Binary.Two A} (hh : Binary.Elementary (H.input 0) ⊤)
    {q : A} (hn : ⊥ < q) : ¬ (host F hr).embeds H q := by
  rintro ⟨f,_,hf,_⟩
  obtain ⟨i⟩ : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  let u := basis (i,i)
  have ne : u+u ≠ 0 := by
    intro he
    have h := congrArg (fun v : X => v (i,i)) he
    simp only [u,basis,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.zero_apply] at h
    exact (show (1:K)+1 ≠ 0 by decide) h
  have e := Binary.forces_two (TG.laws code _) (hf 0) hh (TG.point code u) le_top
  have m := (TG.pointAt (e := code) q u).add (TG.pointAt q u)
  exact hn.not_ge ((Test.trans (rev m) e).trans_eq (TG.separated ne))

structure Model (L : Ladder) (W : Name A) : Prop where
  previous : Binary.Model L W
  size : ¬ lam ≤ ℵ₁
  bounded : ∃ r : V → RealName A, Tables W r ∧
    ∃ F : Operation A (Fin 2), F.run = readRows (test W) ∧
    ∃ H : TensorName A (Fin 2) lam, (∃ hr : Bijection r, H = host F hr) ∧
      H.Laws ⊤ ∧ Bounded H ⊤ ∧ Chart.Presentation r H ∧
      (∀ hr : Bijection r, ∀ q : A, ⊥ < q → ¬ H.embeds (Binary.host F hr) q) ∧
      (∀ hr : Bijection r, ∀ p : A, ⊥ < p → ∃ G : TensorName A (Fin 2) lam,
        G.Laws p ∧ ∀ q : A, ⊥ < q → q ≤ p → ¬ G.embeds (Binary.host F hr) q) ∧
      (∀ p : A, ∀ T : TensorName A (Fin 2) lam, T.Laws p →
        (∀ i, (T.input i).exponent p 3) → T.output.exponent p 3 → T.embeds H p) ∧
      (∀ p : A, ⊥ < p → ∀ T : TensorName A (Fin 2) lam, Bounded T p →
        ∃ q : A, ⊥ < q ∧ q ≤ p ∧ T.embeds H q)
  exact : (tensorsThree A).Exact 1
  exact_charts : (boundedProblem A).Exact 1

theorem interpret (h : Binary.Model L W) : Model L W := by
  obtain ⟨r,hr⟩ := h.previous.tables
  obtain ⟨F,hf,_⟩ := hr.square
  have hb := hr.bijective
  exact ⟨h,Binary.size_gate,⟨r,hr,F,hf,host F hb,⟨hb,rfl⟩,host_laws F hb,host_bounded F hb _,
    Chart.presentation hb F,fun _ _ hq => separate F hb (Binary.input A) hq,
    fun h' _ hp => Binary.no_unrestricted F h' hp,fun _ _ ht hi ho => bounded_embeddings F hb ⟨ht,hi,ho⟩,
    fun p hn _ ht => ⟨p,hn,le_rfl,bounded_embeddings F hb ht⟩⟩,
    exact_bounded F hb,one_exact F hb⟩

theorem successive_ternary (gch : GroundGCH) :
    ∃ (g : IU1635.Gates theta nu) (L : Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧ Intermediate (PosetRO g.Full) L ∧
      ∃ (F : Table g.Full) (e : Roster), Wins F ∧ Function.Surjective e ∧
        Nontrivial (PosetRO (Pair F e)) ∧ IU1635.Preserves (Pair F e) ∧
        IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
        ∃ W : Name (PosetRO (Pair F e)), Model L W := by
  obtain ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hpr,hchain,hsize,W,h⟩ :=
    Binary.successive_bounded gch
  exact ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hpr,hchain,hsize,W,interpret h⟩

end IU.Model1636.Hosts.Ternary
