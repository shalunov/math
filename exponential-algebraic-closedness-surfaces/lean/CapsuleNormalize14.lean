module
public import PfaffCompactBank14
public import CharbonnelLimit14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {X A Q I:Type} [PseudoMetricSpace X] [ProperSpace X] {d:ℕ}

/-- A moving family is flattened using Hausdorff approximation of each individual
bounded approximant. No definable or uniform rate of convergence is needed. -/
theorem Obtained.flatten {W:Q→Set X} {V:A→Set X} {S:Set X} (O:Obtained W S)
    (cover:∀q,Bornology.IsBounded (W q) → ∀ε:ℝ,0<ε → ∃a, Bornology.IsBounded (V a) ∧
      hausdorffEDist (V a) (W q)≤ENNReal.ofReal ε) : Obtained V S := by
  obtain ⟨q,Z,b,cp,lim,mono,eq⟩:=O
  choose a ba ha using fun i j=>cover (q i j) (b i j) _ (radius_pos j)
  refine ⟨a,Z,ba,cp,fun i=>?_,mono,eq⟩
  have zs:Tendsto (fun n=>ENNReal.ofReal (tubeRadius n)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp radius_zero
  have h:Tendsto (fun j=>ENNReal.ofReal (tubeRadius j)+hausdorffEDist (W (q i j)) (Z i)) atTop (𝓝 0):=by
    simpa using zs.add (lim i)
  apply ENNReal.tendsto_nhds_zero.mpr;intro ε pe
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h ε pe] with j hj
  exact (hausdorffEDist_triangle (t:=W (q i j))).trans ((add_le_add (ha i j) le_rfl).trans hj)

theorem Exhausts.flatten {T:Capsule I d} {W:(I→ℝ)→Set (Space d)} (H:Exhausts T W)
    {f:A→(I→ℝ)} {S:Set (Space d)} (O:Obtained (W ∘ f) S) : Obtained T.set S := by
  apply O.flatten
  intro a b ε pe
  obtain ⟨mono,eq⟩:=H (f a)
  have cp:IsCompact (closure (⋃i:ℕ,T.set (Lift14.time (f a) i))) := eq ▸ b.isCompact_closure
  have hd:=mono_hd mono cp
  rw [←eq] at hd
  simp only [hausdorffEDist_closure_right] at hd
  obtain ⟨i,hi⟩:=(ENNReal.tendsto_nhds_zero.mp hd _ (ENNReal.ofReal_pos.mpr pe)).exists
  exact ⟨_,(T.cp _).isBounded,hi⟩

def Positive (S:Set (Space d)) : Prop := ∃k:ℕ,∃T:Capsule (Fin k) d, Obtained T.set S
def Banked (F:A→Set (Space d)) : Prop := ∃k:ℕ,∃T:Capsule (Fin k) d,∀a, Obtained T.set (F a)
theorem Banked.member {F:A→Set (Space d)} (H:Banked F) (a:A) : Positive (F a) :=
  let ⟨k,T,h⟩:=H;⟨k,T,h a⟩
theorem Banked.pieces {F:A→Set (Space d)} (H:Banked F) : ∃K,∀a,PieceCover K (F a) := by
  obtain ⟨k,T,h⟩:=H;obtain ⟨K,b⟩:=T.uniform_pieces;exact ⟨K,fun a=>b _ (h a)⟩
theorem Positive.pieces {S:Set (Space d)} (H:Positive S) : ∃K,PieceCover K S := by
  obtain ⟨k,T,h⟩:=H;obtain ⟨K,b⟩:=T.uniform_pieces;exact ⟨K,b _ h⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
