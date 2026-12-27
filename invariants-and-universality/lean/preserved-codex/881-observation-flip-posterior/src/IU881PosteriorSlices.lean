import IU881PosteriorGraph
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def indexSlices (n a : N M) := wordGraph M (fun j => marked M a (indexClass d n j))

theorem index_slices (n a : N M) :
    wordTable M (ActualBorel M) (fun j => marked M a (indexClass d n j)) ∧
    DisjointRoster M (indexSlices d n a) ∧ RosterUnion M (indexSlices d n a) = inputCell M a := by
  obtain ⟨_,t,h,e⟩ := index_roster d n
  have r : wordTable M (ActualBorel M) (fun j => marked M a (indexClass d n j)) :=
    word_table (vTapeMeet (V.const _) (indexClassV d n (Num.norm (V.root M))))
      (fun j => marked_borel a (index_borel d n j))
  obtain ⟨F,f,s,k,l⟩ := meet_disjoint_union h (inputCell M a)
  have g : Maps M M.omega (ActualBorel M) F := by
    refine ⟨f,fun i v => ?_⟩
    let j : N M := ⟨i,v⟩
    change M.mem (read M F j.v) _
    rw [k,t]
    exact marked_borel a (index_borel d n j)
  have eq : F = indexSlices d n a := by
    apply maps_ext g r.1
    intro i v
    let j : N M := ⟨i,v⟩
    change read M F j.v = read M (wordGraph M _) j.v
    rw [k,t,r.2]
    rfl
  rw [eq,e,meet_top (prefix_borel a)] at l
  exact ⟨r,eq ▸ s,l⟩

def sliceValues (n a : N M) (z : Real M) :=
  Values M (read M (kernelGraph d) z.v) (indexSlices d n a)

theorem slice_values (ad : AD M) (n a : N M) (z : Real M) :
    Maps M M.omega (NumberCuts M) (sliceValues d n a z) ∧
    (∀ j : N M, read M (sliceValues d n a z) j.v = indexWeight d n a j z) ∧
    CountableCutSum M (sliceValues d n a z) = prefixWeight d a z := by
  obtain ⟨r,h,e⟩ := index_slices d n a
  have p := section_probability d (kernel_at_data d ad) z
  have l : Maps M M.omega (ActualBorel M) (indexSlices d n a) := r.1
  refine ⟨law_values p.1 l,fun j => ?_,?_⟩
  · rw [sliceValues,values_read,indexSlices,r.2]
    rfl
  rw [sliceValues,← p.2.2.2 _ l h,e]
  rfl

theorem posterior_finite_product (ad : AD M) (n a : N M) (z : Real M) (i : N M) :
    CutMul M (prefixWeight d a z) (SumTo M (posteriorRow d n a z) i) =
      SumTo M (sliceValues d n a z) i := by
  have r := posterior_row d ad n a z
  obtain ⟨v,t,_⟩ := slice_values d ad n a z
  have p := accScale (accSum r.1 r.2) ((prefix_unit d ad a).r.cut z)
  exact accEq p (accSum v t) (fun j => posterior_product d ad n a j z) i

theorem posterior_increasing (ad : AD M) (n a : N M) (z : Real M) :
    Increasing M (SumBank M (posteriorRow d n a z)) := by
  let F := posteriorRow d n a z
  have m : Maps M M.omega (NumberCuts M) F := (posterior_row d ad n a z).1
  intro i j l
  rw [sumBank_read,sumBank_read]
  revert l
  apply D.ind (r:=fun k => i ≤ k → M.sub (SumTo M F i) (SumTo M F k)) _ _ _ j
  · have k := Num.norm (V.root M)
    exact ((Num.const i).le k).imp (dsub (V.const _) (vSumTo (V.const F) k))
  · rintro (rfl|v)
    · exact subId _
    exact (lt0 i v).elim
  intro k ih u
  rcases u with rfl|v
  · exact subId _
  rw [sumTo_succ m]
  exact subChain (ih (ltS.mp v)) (cut_add_increasing (sumTo_mem m _) (m.2 _ k.ok))

end IU881.Freeze
