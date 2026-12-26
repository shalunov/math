import TensorEmbedding1636

/-! Free input on tagged real labels, with the tag forgotten by the
decoder. Projection onto the first label proves local independence. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps Cardinal IU1645 IU1632 TG
open scoped Classical
abbrev J := V × V
abbrev X := W J

theorem vector_code : Nonempty (X ≃ V) := by
  have hi : ℵ₀ ≤ #V := regular_lam.1.trans_eq (mk_ord_toType lam).symm
  let _ : Infinite V := aleph0_le_mk_iff.mp hi
  apply Cardinal.eq.mp
  apply le_antisymm
  · have h : Function.Injective (fun x : X => x.support) := by
      intro x y he
      change x.support = y.support at he
      ext i
      have hz : x i ≠ 0 ↔ y i ≠ 0 := by rw [← Finsupp.mem_support_iff,← Finsupp.mem_support_iff,he]
      rcases casesK (x i) with h|h
      · exact h.trans (not_not.mp (fun hh => hz.mpr hh h)).symm
      · exact h.trans ((casesK _).resolve_left (hz.mp (h.trans_ne one_ne_zero))).symm
    exact (mk_le_of_injective h).trans ((mk_finset_of_infinite J).le.trans
      (IU1635.prod_bound hi le_rfl le_rfl))
  · apply mk_le_of_injective (f := fun i : V => basis (i,i))
    intro i j he
    have h := congrArg Finsupp.support he
    simp only [basis,Finsupp.support_single _ one_ne_zero,Finset.singleton_inj,Prod.mk.injEq] at h
    exact h.1

def code : X ≃ V := vector_code.some
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}

theorem input (A : Type) [CompleteBooleanAlgebra A] : Elementary (group code) (⊤ : A) := by
  refine ⟨abelian code _,fun b _ x _ => casesName code b x fun c _ u hu => ?_⟩
  have e := hu.add hu
  rw [double] at e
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
  | step i u _ ih =>
    obtain ⟨b,hb,bq,v,hv,hp⟩ := ih hn
    obtain ⟨c,hc,cb,j,hj⟩ := Semi.Nodes.decide_point (l i) hb
    rw [map_add,labels_basis]
    refine ⟨_,hc,cb.trans bq,basis (i,j) + v,
      ((tag_at l hj).add (hv.mono cb)).move (le_top.trans (Section.add_at _ _)),?_⟩
    rw [map_add,proj_basis,hp]

theorem independent_labels : Section.Independent (labels l) := by
  intro q hn u hu
  obtain ⟨b,hb,bq,v,hv,hp⟩ := project_at l u hn
  have hv0 := ground_eq (v := 0) hb hv (bq.trans hu)
  rw [← hp,hv0,map_zero]

end IU.Model1636.Hosts.Binary
