import IU11121RowsTailEvent
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem tail_bound (P : Data V L Z b c g μ)
    (mg : V.Map G V.omega b) (ig : Inc V.toSets G) (un : UnionSeq V.toSets G u)
    (df : Diff V.toSets Z u A) (cz : Cut V.toSets z)
    (freq : ∀ i, V.mem i V.omega → ∃ s, V.mem s b ∧
       Disjoint V.toSets (V.app G i) s ∧ V.sub z (V.app μ s)) :
    V.sub z (V.app μ A) := by
  have mu := P.alg.2.1.2.2.2 _ _ mg un
  have mz := P.alg.2.1.2.1
  have ma := P.diff mz mu df
  have ua : UnionOf V.toSets u A Z := by
    intro x
    rw [df]
    exact ⟨fun m => or_iff_not_imp_left.mpr fun no => ⟨m,no⟩,
      fun h => h.elim (P.sub mu _) And.left⟩
  have add := P.additive mu ma (fun x m w => ((df x).mp w).2 m) ua
  apply reflect_sub cz (P.cut ma) 7
  intro m hm
  obtain ⟨i,mi,close⟩ := P.close_stage mg ig un hm
  obtain ⟨s,ms,dis,le⟩ := freq i mi
  obtain ⟨t,ut⟩ := union_set V (V.app G i) s
  have mb := (mg.2 i mi).1
  have mt := P.cup mb ms ut
  have lb := (sum_grid (P.cut mb) (P.cut ms) (P.cut mt) (P.additive mb ms dis ut) hm).1
  have ub := (sum_grid (P.cut mu) (P.cut ma) (P.cut mz) add hm).2
  apply le_of_add_le_add_left (a:=cost V μ (V.app G i) m)
  calc
    _ ≤ cost V μ (V.app G i) m + cost V μ s m := add_le_add_right (idx_mono cz (P.cut ms) hm le) _
    _ ≤ cost V μ t m + 1 := lb
    _ ≤ cost V μ Z m + 1 := add_le_add_left (P.cm mt mz (P.sub mt) hm) _
    _ ≤ cost V μ u m + cost V μ A m + 2 + 1 := add_le_add_left ub _
    _ ≤ cost V μ (V.app G i) m + (1+(1+1)+1) + cost V μ A m + 2 + 1 :=
      add_le_add_left (add_le_add_left (add_le_add_left close _) _) _
    _ = cost V μ (V.app G i) m + (idx V (V.app μ A) m + 7) := by unfold cost; ring

theorem limsup_lower (std : StandardApp V) (P : Data V L Z b c g μ)
    (mf : V.Map F V.omega b) (cz : Cut V.toSets z)
    (freq : ∀ i, V.mem i V.omega → ∃ j, V.mem j V.omega ∧ V.sub i j ∧
      V.sub z (V.app μ (V.app F j))) :
    ∃ A, V.mem A b ∧ V.sub z (V.app μ A) ∧
      ∀ x, V.mem x A ↔ V.mem x Z ∧ ∀ i, V.mem i V.omega → ∃ j, V.mem j V.omega ∧
        V.sub i j ∧ V.mem x (V.app F j) := by
  obtain ⟨G,mg,ig,ev⟩ := tail_sequence std P.alg.2.1 mf
  obtain ⟨u,mu,un⟩ := union_event P.alg.2.1 mg
  obtain ⟨A,df⟩ := difference V.laws Z u
  refine ⟨A,P.diff P.alg.2.1.2.1 mu df,tail_bound P mg ig un df cz ?_,?_⟩
  · intro i mi
    obtain ⟨j,mj,ij,le⟩ := freq _ mi
    exact ⟨_,(mf.2 _ mj).1,fun x m => ((ev _ mi x).mp m).2 j mj ij,le⟩
  intro x
  rw [df,un]
  refine and_congr_right fun mx => ⟨?_,?_⟩
  · intro no i mi
    by_contra bad
    exact no ⟨i,mi,(ev _ mi x).mpr ⟨mx,fun j mj ij m => bad ⟨j,mj,ij,m⟩⟩⟩
  rintro h ⟨i,mi,m⟩
  obtain ⟨j,mj,ij,hit⟩ := h _ mi
  exact ((ev _ mi _).mp m).2 _ mj ij hit

end
end IU11121.Spectra.FreshRows
