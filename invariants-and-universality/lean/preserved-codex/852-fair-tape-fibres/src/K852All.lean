import K852Selection
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

/-- One set of quotient points, with the original universal quantifier
over the entire preimage. The starting coordinate may depend on t. -/
def good (M : Model.{u}) (Y q g : M.obj) (h : Fn M) :=
  IU851.Cut M Y (fun y => Dominates M q g y h)

theorem good_iff (Y q g : M.obj) {h : Fn M} (r : Inside h) (y : M.obj) :
    M.mem y (good M Y q g h) ↔ M.mem y Y ∧ Dominates M q g y h :=
  IU851.cut_spec _ (dominatesD q g (V.root _) (FnV.fixed r)) y

def Data (M : Model.{u}) (q g s : M.obj) (h : Fn M) (B : Real M) :=
  ∃ R G b : M.obj, ∃ C E : Real M,
    Typed M R ∧ Total M R ∧ (∀ a y, Rel R a y ↔ FibreRelation M q g s a y) ∧
    Borel G C ∧ Small E ∧ (∀ a y, ¬AllOpen E a → Rel G a y → Rel R a y) ∧
    Assignment M b ∧ (∀ a : Real M, Graph (coordinate M G a) (read M b a.v)) ∧
    Quantiles (coordinate M G) h ∧
    (∀ k, Thin (fun a => ∃ n, k ≤ n ∧ h n < coordinate M G a n) k) ∧
    (∀ a, Miss M G h E a → AllOpen B a)

/-- A statement for every internal input graph, without a law or
existence assumption on a sampler. It applies even without measurability
of the map, of the quotient or of the assignment. -/
theorem all_fibres (M : Model.{u}) (ad : AD M) (Y q g s : M.obj)
    (onto : IU851.Surjection M Y q) (small : IU851.CountableFibres M Y q)
    (map : IU851.Into M (IU851.C M) (IU851.C M) s) :
    ∃ h : Fn M, Inside h ∧ ∃ B : Real M, Small B ∧ Data M q g s h B ∧
      ∀ a : Real M, ¬AllOpen B a → M.mem (point M q s a) (good M Y q g h) ∧
        ∀ t, M.mem t (IU851.fibre M q (point M q s a)) →
          EventuallyLE (val M (read M g t)) h := by
  obtain ⟨R,t,u,e⟩ := relation_exists g onto small map
  obtain ⟨G,C,E,c,p,z⟩ := printed_local_selection_measure_821 M ad R t u
  obtain ⟨b,r,k⟩ := coordinate_graph M G
  obtain ⟨h,l,w⟩ := least_quantiles ad (coordinateD M G)
  obtain ⟨B,v,o⟩ := common_null ad G p l w
  refine ⟨h,l,B,v,⟨R,G,b,C,E,t,u,e,c,p,z,r,k,w,exceedance_sum ad (coordinateD M G) l w,o⟩,
    fun a n => ?_⟩
  have rel := (e a _).mp (z a _ (fun m => n (o a (.inl m))) (chosen_rel c a))
  have y : M.mem (point M q s a) Y := onto.1.2 _ (map.2 _ ((M.power_spec _ _).mpr a.sub))
  have j : EventuallyLE (coordinate M G a) h := not_not.mp (fun d => n (o a (.inr d)))
  have d : Dominates M q g (point M q s a) h :=
    fun t ht r => eventual_trans (rel t ht r) j
  refine ⟨(good_iff _ _ _ l _).mpr ⟨y,d⟩,fun t ht => ?_⟩
  exact (IU851.mem_fibre _ _ _).mp ht |>.elim (d t)
end IU852FO
