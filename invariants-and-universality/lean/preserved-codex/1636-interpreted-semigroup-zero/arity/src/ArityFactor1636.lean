import ArityLabels1636

/-! Factoring an arbitrary internal table through a single measurable
operation. No regularity or absoluteness assumption on the table. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Cardinal
open scoped Classical
variable {A J K : Type} [CompleteBooleanAlgebra A]
    {I D X : Name A} {r : J → Name A} {s : K → Name A}

theorem relabel_inputs (h : Listing I r) (k : Listing D s)
    (g : J → K → RealName A) (u : J → K) (V : Ultra A) :
    Relabel (obj V I) (obj V (labelName r s g)) (obj V (tupleNames r s u))
      (obj V (inputName r (fun i => g i (u i)))) := by
  let l := labelName r s g
  let t := tupleNames r s u
  let a i := g i (u i)
  let w := inputName r a
  let P (W : Ultra A) (i : Obj W) := ∀ x y, Edge (obj W t) i x → Edge (obj W w) i y →
    Edge (obj W l) (opair i x) y
  refine h.every (S := P) ?_ ?_ V
  · intro j
    unfold P
    open SectionName in
      exact Local.all fun x => Local.all fun y =>
        ((raw t).edge (raw j) (raw x)).imp (((raw w).edge (raw j) (raw y)).imp
          ((raw l).edge ((raw j).ordered (raw x)) (raw y)))
  · intro j W x y ex ey
    have ht := zip_arr W h (Y := D) (s := s ∘ u) (fun _ => k.entry _)
    rw [ht.unique ex (zip_point W r (s ∘ u) j),
      (real_zip h a W).unique ey (zip_point W r (real ∘ a) j),opair_at]
    exact zip_point W (cross r s) (fun i => real (g i.1 i.2)) (j,u j)

theorem factor_rows (h : Listing I r) {s : Hosts.V → Name A} (k : Listing D s)
    (hx : ∀ V, FunctionSet (obj V X) (obj V I) (reals V))
    (F : Hosts.Operation A J) (G : Name A)
    (edge : ∀ V x, obj V x ∈ obj V X →
      Edge (obj V G) (obj V x) (R V (F.run (readTuple r x)))) (V : Ultra A) :
    RepresentsAll (obj V I) (obj V D) (obj V X) (obj V (listName (tupleNames r s))) (obj V G) := by
  intro T ht
  obtain ⟨t,rfl⟩ := onto V T
  obtain ⟨g,hg⟩ := F.all (fun u => realRead t (tupleNames r s u))
  let l := labelName r s g
  let Y := listName (tupleNames r s)
  refine ⟨obj V l,label_arr h k g V,fun b hb => ?_⟩
  let P (W : Ultra A) (z : Obj W) := Arr (obj W t) (obj W Y) (reals W) →
    DecodesAt (obj W I) (obj W X) (obj W t) (obj W G) (obj W l) z
  refine Local.list (S := P) (tupleNames r s) ?_ ?_ V b hb ht
  · intro j
    unfold P
    open SectionName in
      exact ((raw t).arrow (raw Y) re).imp
        ((raw I).decodes (raw X) (raw t) (raw G) (raw l) (raw j))
  · intro u W hw
    let a i := g i (u i)
    have ha := (hx W _).mpr (real_zip h a W)
    refine ⟨_,ha,relabel_inputs h k g u W,fun z hz => ?_⟩
    have he := edge W _ ha
    rw [zipped_inputs h a] at he
    rw [← read_true W hw hz,hg u]
    exact he

theorem arity_at [Fintype J] (h : Listing I r) {s : Hosts.V → Name A} (k : Listing D s)
    (F : Hosts.Operation A J) (V : Ultra A) : UniversalArity (obj V I) (obj V D) := by
  obtain ⟨X,hx⟩ := all_functions I (powerName (omegaName A))
  have hf (W) : FunctionSet (obj W X) (obj W I) (reals W) := by
    rw [reals,naturals,basis,power_obj];exact hx W
  obtain ⟨G,hG⟩ := operation_graph r hf (fun i W => W.up (h.entry i) W.top) F
  let _ : Nonempty Hosts.V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  exact ⟨_,_,_,hf V,tuple_set h k V,(hG V).1,factor_rows h k hf F G (fun W => (hG W).2) V⟩
end IU.Model1636.Extension
