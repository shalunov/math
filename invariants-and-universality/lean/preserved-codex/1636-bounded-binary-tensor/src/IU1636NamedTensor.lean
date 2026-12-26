import TensorBoundary1636

/-! §16.3.6 on the retained forcing. The tensor row here is exactly
the bounded case T₂[2]. There is no claim for unrestricted tensors. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps Cardinal EastonGround IU1632 IU1633 IU1633.Names IU1645
open EastonBV LockedRows
variable {A : Type} [CompleteBooleanAlgebra A] {L : Ladder} {W : Name A}

def tensorsTwo (A : Type) [CompleteBooleanAlgebra A] : Problem A where
  Guest := TensorName A (Fin 2) lam
  Host := TensorName A (Fin 2) lam
  guest p T := Bounded T p
  host p T := Bounded T p
  fits p T H := T.embeds H p

theorem exact_bounded (F : Operation A (Fin 2)) {r : V → RealName A} (hr : Bijection r) :
    (tensorsTwo A).Exact 1 := by
  refine Problem.ofBounds (fun p => ?_) ?_
  · obtain ⟨f,hf,h⟩ := one_cover F hr p
    exact ⟨f,fun j => (hf j).1,h⟩
  intro τ hτ b hb h
  obtain ⟨_,_,hc⟩ := h
  obtain ⟨_,_,_,i,_⟩ := hc b hb le_rfl (host F hr) (host_bounded F hr b)
  have ht : τ = 0 := by simpa using hτ
  subst τ
  exact isEmptyElim i

theorem size_gate : ¬ lam ≤ ℵ₁ := nu_lt_lam.not_ge

structure Model (L : Ladder) (W : Name A) : Prop where
  previous : Cases L W
  bounded : ∃ r : V → RealName A, Tables W r ∧
    ∃ F : Operation A (Fin 2), F.run = readRows (test W) ∧
    ∃ H : TensorName A (Fin 2) lam, (∃ hr : Bijection r, H = host F hr) ∧
      H.Laws ⊤ ∧ Bounded H ⊤ ∧ Chart.Presentation r H ∧
      (∀ p : A, ∀ T : TensorName A (Fin 2) lam, T.Laws p →
        (∀ i, (T.input i).exponent p 2) → T.output.exponent p 2 → T.embeds H p) ∧
      (∀ p : A, ⊥ < p → ∀ T : TensorName A (Fin 2) lam, Bounded T p →
        ∃ q : A, ⊥ < q ∧ q ≤ p ∧ T.embeds H q)
  exact : (tensorsTwo A).Exact 1
  exact_charts : (boundedProblem A).Exact 1

theorem interpret (h : Cases L W) : Model L W := by
  obtain ⟨r,hr⟩ := h.tables
  obtain ⟨F,hf,_⟩ := hr.square
  have hb := hr.bijective
  exact ⟨h,⟨r,hr,F,hf,host F hb,⟨hb,rfl⟩,host_laws F hb,host_bounded F hb _,
    Chart.presentation hb F,fun _ _ ht hi ho => bounded_embeddings F hb ⟨ht,hi,ho⟩,
    fun p hn _ ht => ⟨p,hn,le_rfl,bounded_embeddings F hb ht⟩⟩,
    exact_bounded F hb,one_exact F hb⟩

theorem successive_bounded (gch : GroundGCH) :
    ∃ (g : IU1635.Gates theta nu) (L : Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧ Intermediate (PosetRO g.Full) L ∧
      ∃ (F : Table g.Full) (e : Roster), Wins F ∧ Function.Surjective e ∧
        Nontrivial (PosetRO (Pair F e)) ∧ IU1635.Preserves (Pair F e) ∧
        IU1635.CC (Pair F e) lam ∧ #(Pair F e) ≤ theta ∧
        ∃ W : Name (PosetRO (Pair F e)), Model L W := by
  obtain ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hpr,hchain,hsize,W,h⟩ :=
    successive_cases gch
  exact ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hpr,hchain,hsize,W,interpret h⟩

end IU.Model1636.Hosts.Binary
