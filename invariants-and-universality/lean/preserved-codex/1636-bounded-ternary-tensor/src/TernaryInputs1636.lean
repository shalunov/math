import TernaryEmbedding1636

/-! Free input on tagged real labels, with the tag forgotten by the
decoder. Projection onto the first label proves local independence. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Steps Cardinal IU1645 IU1632 TG
open scoped Classical
abbrev J := V × V
abbrev X := W J

theorem vector_code : Nonempty (X ≃ V) := by
  have hi : ℵ₀ ≤ #V := regular_lam.1.trans_eq (mk_ord_toType lam).symm
  let _ : Infinite V := aleph0_le_mk_iff.mp hi
  apply Cardinal.eq.mp
  apply le_antisymm
  · let f (x : X) := x.support.image fun i => (i,x i)
    have h : Function.Injective f := by
      have eq (x y : X) (he : f x = f y) (i : J) (hi : x i ≠ 0) : x i = y i := by
        have hm : (i,x i) ∈ f y := he ▸ Finset.mem_image_of_mem (fun j => (j,x j))
          (Finsupp.mem_support_iff.mpr hi)
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp hm
        cases Prod.mk.inj e |>.1
        exact (Prod.mk.inj e).2.symm
      intro x y he
      ext i
      by_cases hx : x i = 0
      · by_cases hy : y i = 0
        · exact hx.trans hy.symm
        exact (eq y x he.symm i hy).symm
      exact eq x y he i hx
    exact (mk_le_of_injective h).trans ((mk_finset_of_infinite (J × K)).le.trans
      (IU1635.prod_bound hi (IU1635.prod_bound hi le_rfl le_rfl) (mk_le_aleph0.trans hi)))
  · apply mk_le_of_injective (f := fun i : V => basis (i,i))
    intro i j he
    have h := congrArg Finsupp.support he
    simp only [basis,Finsupp.support_single _ one_ne_zero,Finset.singleton_inj,Prod.mk.injEq] at h
    exact h.1

def code : X ≃ V := vector_code.some
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}

theorem input (A : Type) [CompleteBooleanAlgebra A] : Elementary (group code) (⊤ : A) := by
  refine ⟨abelian code _,fun b _ x _ => casesName code b x fun c _ u hu => ?_⟩
  have e := (hu.add hu).add hu
  rw [three_vec] at e
  exact e

def proj := Finsupp.linearCombination K (fun j : J => basis j.1)

@[simp] theorem proj_basis (j : J) : proj (basis j) = basis j.1 := by
  rw [proj,basis,Finsupp.linearCombination_single,one_smul]

variable (l : V → Point A)
def tag (i : V) : Section (input A) :=
  ⟨(l i).mix fun j => point code (basis (i,j)),le_top,by rw [compl_top]; exact bot_le⟩

def labels := Finsupp.linearCombination K (tag l)
@[simp] theorem labels_basis (i : V) : labels l (basis i) = tag l i := by
  rw [labels,basis,Finsupp.linearCombination_single,one_smul]

theorem tag_at {i j : V} (hh : q ≤ (l i).piece j) :
    At code q (tag l i).val (basis (i,j)) := hh.trans ((l i).mix_at _ j)

theorem ground_eq {x : Point A} {u v : X} (hn : ⊥ < q)
    (hu : At code q x u) (hv : At code q x v) : u = v := by
  by_contra he
  exact hn.not_ge ((Test.trans (rev hu) hv).trans_eq (separated he))

theorem project_at (u : W V) (hn : ⊥ < q) :
    ∃ b : A, ⊥ < b ∧ b ≤ q ∧ ∃ v : X, At code b (labels l u).val v ∧ proj v = u := by
  induction u using span_ind generalizing q with
  | zero =>
    rw [map_zero]
    exact ⟨q,hn,le_rfl,0,pointAt _ _,map_zero _⟩
  | step i k u _ hk ih =>
    obtain ⟨b,hb,bq,v,hv,hp⟩ := ih hn
    obtain ⟨c,hc,cb,j,hj⟩ := Semi.Nodes.decide_point (l i) hb
    have addAt {x y : Section (input A)} {a b : X} (hx : At code c x.val a) (hy : At code c y.val b) :
        At code c (x+y).val (a+b) := (hx.add hy).move (le_top.trans (Section.add_at _ _))
    rw [map_add]
    rcases (casesK k).resolve_left hk with rfl|rfl
    · rw [show Finsupp.single i (1:K) = basis i from rfl,labels_basis]
      exact ⟨_,hc,cb.trans bq,_,addAt (tag_at l hj) (hv.mono cb),by rw [map_add,proj_basis,hp]⟩
    rw [single_two,map_add,labels_basis]
    exact ⟨_,hc,cb.trans bq,_,addAt (addAt (tag_at l hj) (tag_at l hj)) (hv.mono cb),
      by rw [map_add,map_add,proj_basis,hp]⟩

theorem independent_labels : Section.Independent (labels l) := by
  intro q hn u hu
  obtain ⟨b,hb,bq,v,hv,hp⟩ := project_at l u hn
  have hv0 := ground_eq (v := 0) hb hv (bq.trans hu)
  rw [← hp,hv0,map_zero]

end IU.Model1636.Hosts.Ternary
