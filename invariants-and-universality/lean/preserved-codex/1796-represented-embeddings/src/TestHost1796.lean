import BooleanRows1796

/-! A neighborhood of the identity has a Boolean membership value on every section.
A dense family need only approximate a point locally. The chosen approximant is
a partition of unity, not a single global member of the dense family. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

theorem refine_cover {I : Type u} (f : I → B) (h : ⨆ i, f i = ⊤) :
    ∃ a : Index B I, ∀ i, a.piece i ≤ f i := by
  classical
  let earlier (i : I) := ⨆ j, ⨆ _ : WellOrderingRel j i, f j
  let a (i : I) := (earlier i)ᶜ ⊓ f i
  have cover (i : I) : f i ≤ ⨆ j, a j := by
    induction i using (IsWellOrder.wf (r := WellOrderingRel)).induction with
    | h i ih =>
      apply BV.split (earlier i)
      · exact inf_le_right.trans (iSup_le fun j => iSup_le fun hj => ih j hj)
      · rw [inf_comm]
        exact le_iSup a i
  have dis {i j : I} (hij : WellOrderingRel i j) : Disjoint (a i) (a j) :=
    disjoint_compl_right.mono (inf_le_right.trans
      (le_iSup_of_le i (le_iSup_of_le hij le_rfl) : f i ≤ earlier j)) inf_le_left
  have pair : ∀ ⦃i j : I⦄, i ≠ j → Disjoint (a i) (a j) := by
    intro i j ne
    rcases trichotomous_of WellOrderingRel i j with h | h | h
    · exact dis h
    · exact (ne h).elim
    · exact (dis h).symm
  exact ⟨⟨a,top_unique (h.ge.trans (iSup_le cover)),pair⟩,fun _ => inf_le_right⟩

structure Host (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) where
  H : Type u
  [group : Group H]
  U : Color κ → H → B
  refine : ∀ i, ∃ j, ∀ x y, U j x ⊓ U j y ≤ U i (x⁻¹ * y)
  dense : ∀ i, ∃ d : Color κ → H, ∀ x, (⨆ a, U i ((d a)⁻¹ * x)) = ⊤
  kind : (∃ s : ℕ → Color κ, ∀ x, (∀ n, U (s n) x = ⊤) → x = 1) ∨
    (∀ i g x, U i x ≤ U i (g * x * g⁻¹))

attribute [instance] Host.group

namespace Host
variable (G : Host B κ)

def Close (s : ℕ → Color κ) (x y : G.H) : Prop :=
  ∀ n, G.U (s n) (x⁻¹ * y) = ⊤

theorem profile (s : ℕ → Color κ) (card : #(Index B (Color κ)) = κ)
    (pow : κ ^ ℵ₀ = κ) :
    ∃ e : G.H → Color κ, ∀ x y, e x = e y → G.Close s x y := by
  choose j hj using fun n => G.refine (s n)
  choose d hd using fun n => G.dense (j n)
  choose a ha using fun (x : G.H) n =>
    refine_cover (fun i => G.U (j n) ((d n i)⁻¹ * x)) (hd n x)
  have sz : #(ℕ → Index B (Color κ)) = #(Color κ) := by
    rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0, card, pow, Color, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp sz
  refine ⟨fun x => e (a x),fun x y h n => top_unique ?_⟩
  have he := e.injective h
  refine (a x n).total.ge.trans (iSup_le fun i => ?_)
  have h' : (a x n).piece i ≤ G.U (j n) ((d n i)⁻¹ * y) := he ▸ ha y n i
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
    (le_inf (ha x n i) h').trans (hj n _ _)

def test (i : Color κ) (l : List G.H) := G.U i l.prod

/-- Abstract compression of an identity test. The decoder can use the test index
and the entire sequence at a tagged face, but cannot see the deleted coordinate. -/
structure Compression (i : Color κ) where
  fine : Color κ
  middle : Color κ
  encode : G.H → Color κ
  repr : Color κ → G.H
  lower : ∀ l : List G.H, G.test fine l ≤ G.test middle (l.map (repr ∘ encode))
  upper : ∀ l : List G.H, G.test middle (l.map (repr ∘ encode)) ≤ G.test i l

theorem compress (card : #(Index B (Color κ)) = κ) (pow : κ ^ ℵ₀ = κ)
    (i : Color κ) : Nonempty (G.Compression i) := by
  classical
  choose j hj using G.refine
  obtain sep | inv := G.kind
  · obtain ⟨s,hs⟩ := sep
    obtain ⟨e,he⟩ := G.profile s card pow
    have inj : Function.Injective e := fun x y h => inv_mul_eq_one.mp (hs _ (he x y h))
    have h := Function.leftInverse_invFun inj
    have l : Function.invFun e ∘ e = id := funext h
    exact ⟨⟨i,i,e,Function.invFun e,fun a => by rw [l,List.map_id],
      fun a => by rw [l,List.map_id]⟩⟩
  · let s : ℕ → Color κ := Nat.rec (j i) (fun _ => j)
    obtain ⟨e,he⟩ := G.profile s card pow
    let r := Function.invFun e
    have agree (x : G.H) : e (r (e x)) = e x :=
      Function.invFun_eq (f := e) (Set.mem_range_self x)
    have prod (l : List G.H) : G.Close s l.prod (l.map (r ∘ e)).prod ∧
        G.Close s (l.map (r ∘ e)).prod l.prod := by
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil]
        exact ⟨he _ _ rfl,he _ _ rfl⟩
      | cons x l ih =>
        have join {x y z w : G.H} (a : G.Close s y x) (b : G.Close s z w) :
            G.Close s (x*z) (y*w) := by
          intro n
          have h := (le_inf ((a (n+1)).ge.trans (inv _ z⁻¹ _))
            (b (n+1)).ge).trans (hj (s n) _ _)
          apply top_unique
          convert h using 2
          group
        simp only [List.map_cons,List.prod_cons,Function.comp_apply]
        exact ⟨join (he _ _ (agree x)) ih.1,join (he _ _ (agree x).symm) ih.2⟩
    have step {x y : G.H} {a : Color κ} (h : G.U (j a) (y⁻¹*x) = ⊤) :
        G.U (j a) x ≤ G.U a y := by
      have r0 := (le_inf (le_top.trans (h.ge.trans (inv _ x _))) le_rfl).trans (hj a _ x)
      convert r0 using 2
      group
    exact ⟨⟨j (j i),j i,e,r,fun l => step ((prod l).2 1),fun l => step ((prod l).1 0)⟩⟩

end Host
end FixedCardinal.SectionHost
