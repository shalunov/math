import IU881PriceError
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
variable (d : PriceData M)

/-- The actual finite initial segment of the word-indexed partition. -/
def binGraph (m : N M) := graphOn M (pow m).v (fun t => priceBin d m (asN M t))
def gridGraph (m : N M) := graphOn M (pow m).v (fun t => gridCut m (asN M t))

theorem bin_graph (m : N M) :
    Maps M (pow m).v (ActualBorel M) (binGraph d m) ∧
    ∀ i, i < pow m → read M (binGraph d m) i.v = priceBin d m i := by
  have v := binV d (Num.const m) (Num.norm (V.root M))
  refine ⟨maps_graph v (fun _ _ => borel_diff_two (upper_borel d _ _) (upper_borel d _ _)),?_⟩
  intro i l
  have z : M.mem i.v (pow m).v := l
  rw [binGraph,rd_graph v z,asN_v]

theorem grid_graph (m : N M) :
    Maps M (pow m).v (NumberCuts M) (gridGraph m) ∧
    ∀ i, i < pow m → read M (gridGraph m) i.v = gridCut m i := by
  have v := gridV (Num.const m) (Num.norm (V.root M))
  refine ⟨maps_graph v (fun _ _ => grid_mem _ _),?_⟩
  intro i l
  have z : M.mem i.v (pow m).v := l
  rw [gridGraph,rd_graph v z,asN_v]

theorem upper_nested (m i j : N M) : i ≤ j → M.sub (upperBin d m j) (upperBin d m i) := by
  apply D.ind (r:=fun k => i ≤ k → M.sub (upperBin d m k) (upperBin d m i)) _ _ _ j
  · have k := Num.norm (V.root M)
    exact ((Num.const i).le k).imp (dsub (upperV d (Num.const _) k) (V.const _))
  · rintro (rfl|l)
    · exact subId _
    exact (lt0 i l).elim
  intro k ih l
  rcases l with rfl|u
  · exact subId _
  exact subChain (upper_down d m k) (ih (ltS.mp u))

theorem disjoint_bins (m i j : N M) (l : i < j) (t : M.obj)
    (h : M.mem t (priceBin d m i)) (k : M.mem t (priceBin d m j)) : False :=
  ((clopenDiff_spec _ _ _).mp h).2
    (upper_nested d m _ _ (Sle.mpr l) t ((clopenDiff_spec _ _ _).mp k).1)

theorem finite_rounding (m : N M) (x : Real M) :
    ∃! i : N M, i < pow m ∧ M.mem x.v (read M (binGraph d m) i.v) ∧
      M.sub (read M (gridGraph m) i.v) (rawPrice d x.v) ∧
      M.sub (rawPrice d x.v) (CutAdd M (read M (gridGraph m) i.v) (mesh m)) := by
  obtain ⟨i,l,b⟩ := bin_exists d m x
  refine ⟨i,⟨l,?_⟩,?_⟩
  · rw [(bin_graph d m).2 _ l,(grid_graph m).2 _ l]
    exact ⟨b,bin_round d m i b⟩
  rintro j ⟨z,v,_⟩
  rw [(bin_graph d m).2 _ z] at v
  rcases total j i with (h|h)|h
  · exact h
  · exact (disjoint_bins d m _ _ h _ v b).elim
  exact (disjoint_bins d m _ _ h _ b v).elim
end IU881.Freeze
