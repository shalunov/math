module

public import LocalPacking

/-!
A finite local version of the gluing in BorelProof.TwoScale and
BorelProof.Kernel. The number of cuts depends only on the horizontal
group. The number of gluing steps may depend on the ambient test.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window.Locality

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {K : Subgroup G}
  {T S D : Set G} {A B : Set X} {d m q : ℕ} {W V : Fin q → Set X}
  (L : Locality G X)

structure Stage (S T : Set G) (d : ℕ) (A : Set X) (W : Fin q → Set X) : Prop where
  localSet : ∀ j, L.good (W j)
  cut : ∀ j, Small T (W j) d
  protect : ∀ j, Small S (tube T (W j)) d
  rest : Small S (remaining A W) d

theorem beginStage (S T : Set G) : L.Stage S T 1 ∅ (fun _ : Fin q => ∅) := by
  refine ⟨fun _ => L.empty,fun _ => small_empty _ _,?_,?_⟩
  · intro j
    refine (small_empty S 1).sub Subset.rfl ?_
    exact fun _ ⟨_,hx,_⟩ => hx.elim
  exact (small_empty S 1).sub Subset.rfl sdiff_subset

theorem extendStage (hs : Test S) (ht : Test T) (h : L.Stage S T d A W)
    (loc : ∀ j, L.good (V j)) (cut : ∀ j, Small (localT (localS S d) T) (V j) m)
    (cover : ∀ x ∈ B, ∃ j, x ∈ V j) :
    L.Stage S T (enlarged (localS S d) T d m) (A ∪ B) (attach (localS S d) T W V) := by
  refine ⟨fun j => L.either (h.localSet j)
      (L.diff (L.nearby (hs.localS d).fin (loc j)) (L.nearby ht.fin (h.localSet j))),
    fun j => (h.cut j).collar_bound (hs.localS d) ht (cut j),
    fun j => (h.protect j).tube_collar hs ht (cut j),
    remaining_glue hs ht h.rest h.protect ?_⟩
  apply (small_empty _ _).sub Subset.rfl
  intro x hx
  obtain ⟨j,hj⟩ := cover x hx.1
  exact ((remaining_iff.mp hx).2 j hj).elim

/-- Plan the entire finite sequence of local tests first. The coloring
of the exterior edges can then be selected once for their union. -/
theorem prep (hs : Test S) (ht : Test T) (base : L.Palette K 1 q)
    (fac : ∀ d, localT (localS S d) T ⊆ D * (K : Set G)) (n k : ℕ) :
    ∃ d, ∃ U : Set G, U.Finite ∧ U ⊆ D * (K : Set G) ∧
      ∀ f : X → Fin n, L.Fib f → (∀ x g, g ∈ U → f x = f (g • x) → g ∈ K) →
      ∃ W : Fin q → Set X, L.Stage S T d {x | (f x).val < k} W := by
  induction k with
  | zero =>
    refine ⟨1,∅,finite_empty,empty_subset _,?_⟩
    intro f _ _
    rw [show {x | (f x).val < 0} = ∅ by ext; simp]
    exact ⟨_,L.beginStage _ _⟩
  | succ k ih =>
    obtain ⟨d,U,hu,sub,old⟩ := ih
    let T' := localT (localS S d) T
    have ft := ((hs.localS d).localT ht).fin
    obtain ⟨c,mc,_,a,ca⟩ := base (T' ∩ (K : Set G)) (ft.inter_of_left _)
      (by rw [one_mul]; exact inter_subset_right)
    refine ⟨enlarged (localS S d) T d a,U ∪ T',hu.union ft,union_subset sub (fac d),?_⟩
    intro f mf sep
    obtain ⟨W,ok⟩ := old f mf (fun x g h => sep x g (.inl h))
    let Y := {x | (f x).val = k}
    have my : L.good Y := L.tabulate (g := fun x => (f x).val) mf
      (fun _ _ e => congrArg Fin.val e) k
    let V (j) := Y ∩ {x | c x = j}
    have cut (j) : Small T' (V j) a := by
      refine (ca j).transfer inter_subset_right ?_
      rintro x hx _ hy ⟨g,hg,rfl⟩
      exact ⟨g,⟨hg,sep x g (.inr hg) (Fin.ext (hx.1.trans hy.1.symm))⟩,rfl⟩
    have cover (x) (hx : x ∈ Y) : ∃ j, x ∈ V j := ⟨c x,hx,rfl⟩
    rw [show {x | (f x).val < k+1} = {x | (f x).val < k} ∪ Y by
      ext x; simp only [Y,mem_union,mem_ofPred_eq]; omega]
    exact ⟨_,L.extendStage hs ht ok (fun j => L.both my (mc j)) cut cover⟩

def Cuts (K : Subgroup G) (q : ℕ) :=
  ∀ S : Set G, Test S → S ⊆ (K : Set G) → ∀ T : Set G, Test T →
  ∃ d, ∃ W : Fin q → Set X, L.Stage S T d univ W

theorem cuts [IsCancelSMul G X] [Group.IsNilpotent K] [K.Normal]
    (fg : K.FG) : ∃ q, L.Cuts K q := by
  obtain ⟨q,base⟩ := L.palette fg (Test.unit G)
  refine ⟨q+1,?_⟩
  intro S hs sk T ht
  obtain ⟨F,_,fk,fac⟩ := factor_word S T hs.fin ht.fin sk (fun _ _ => norm _)
  have push (d : ℕ) : localT (localS S d) T ⊆ (T*T) * (K : Set G) := by
    have sub : T ⊆ Factored T S := fun t h =>
      mem_mul.mpr ⟨t,h,1,Subgroup.one_mem _,mul_one _⟩
    exact (fac _ _ (Test.pow_closure S (d+2)) sub).trans
      (mul_subset_mul_left (show (Subgroup.closure F : Set G) ⊆ (K : Set G) from
        (Subgroup.closure_le _).mpr fk))
  have tt : Test (T*T) := by simpa only [sq] using ht.pow 2
  obtain ⟨n,large⟩ := L.palette fg tt
  obtain ⟨d,U,hu,uk,build⟩ := L.prep hs ht base push (n+1) (n+1)
  obtain ⟨f,mf,sep,_⟩ := large U hu uk
  obtain ⟨W,w⟩ := build f mf sep
  rw [show {x | (f x).val < n+1} = univ from eq_univ_iff_forall.mpr (fun x => (f x).isLt)] at w
  exact ⟨d,W,w⟩

end Weiss.Window.Locality
end
end
