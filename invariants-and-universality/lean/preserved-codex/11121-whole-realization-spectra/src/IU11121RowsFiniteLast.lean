import IU11121RowsMarkedActions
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

def LastIn (V : ZFCModel.{0}) (F i : V.obj) :=
  V.mem i F ∧ ∀ k, V.mem k F → V.mem k i ∨ k = i

theorem finite_last (ord : V.Ordinal J) (sub : V.sub F J) (fin : FiniteSet V F) :
    F = V.empty ∨ ∃ i, LastIn V F i := by
  obtain ⟨A,ra⟩ := V.cut (V.power J) (V.env V.empty) (fun z =>
    z 0 = z 1 ∨ ∃ i, LastIn V (z 0) i) (by unfold LastIn; sets16410)
  have read (s) : V.mem s A ↔ V.sub s J ∧ (s = V.empty ∨ ∃ i, LastIn V s i) := by
    rw [ra,V.laws.power_spec]
    exact Iff.rfl
  apply ((read F).mp (finite_induction A ?_ ?_ ⟨sub,fin⟩)).2
  · exact (read _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,.inl rfl⟩
  intro t i _ mi _ mt
  obtain ⟨st,h⟩ := (read _).mp mt
  refine (read _).mpr ⟨fun k m => ((V.adjoin_iff _ _ _).mp m).elim (st k)
    (fun eq => eq.symm ▸ mi),.inr ?_⟩
  have ad := (V.adjoin_iff t i i).mpr (.inr rfl)
  rcases h with rfl|⟨j,mj,prev⟩
  · refine ⟨i,ad,fun _ m => ?_⟩
    exact .inr (((V.adjoin_iff _ _ _).mp m).resolve_left (V.laws.empty_spec _))
  by_cases ji : V.mem j i
  · refine ⟨i,ad,?_⟩
    intro k m
    rcases (V.adjoin_iff _ _ _).mp m with h|eq
    · exact .inl ((prev k h).elim ((ord_mem ord mi).1 _ ji k) (fun e => e.symm ▸ ji))
    exact .inr eq
  refine ⟨j,(V.adjoin_iff _ _ _).mpr (.inl mj),?_⟩
  intro k m
  rcases (V.adjoin_iff _ _ _).mp m with h|rfl
  · exact prev k h
  rcases ord.2.2 _ _ mi (st _ mj) with eq|h|h
  · exact .inr eq
  · exact .inl h
  exact (ji h).elim

theorem last_induction (ord : V.Ordinal J) (sub : V.sub F J) (fin : FiniteSet V F)
    (base : V.mem V.empty A)
    (step : ∀ i t, V.mem i F → V.sub t F → V.sub t i → V.mem t A →
      V.mem (V.adjoin t i) A) : V.mem F A := by
  obtain ⟨B,hB⟩ := V.cut F (push F (V.env A))
    (fun z => ∃ t, V.sub t (z 1) ∧ LastIn V t (z 0) ∧ ¬V.mem t (z 2))
    (by unfold LastIn; sets16410)
  by_contra no
  rcases finite_last ord sub fin with e|⟨i,li⟩
  · exact no (e.symm ▸ base)
  obtain ⟨k,mk,min⟩ := V.laws.foundation B
    (nonempty_set ((hB i).mpr ⟨li.1,F,fun _ m => m,li,no⟩))
  obtain ⟨mf,t,st,last,bad⟩ := (hB _).mp mk
  obtain ⟨s,hs⟩ := V.cut t (V.env k) (fun z => V.mem (z 0) (z 1)) (by sets16410)
  have sf : V.sub s F := fun _ m => st _ ((hs _).mp m).1
  have sk : V.sub s k := fun _ m => ((hs _).mp m).2
  have eq : V.adjoin s k = t := by
    apply V.laws.ext
    intro z
    rw [V.adjoin_iff]
    exact ⟨fun h => h.elim (fun u => ((hs _).mp u).1) (fun e => e.symm ▸ last.1),
      fun m => (last.2 _ m).imp_left fun h => (hs _).mpr ⟨m,h⟩⟩
  apply bad
  rw [← eq]
  apply step k s mf sf sk
  rcases finite_last ord (join_sub (V:=V) sf sub) (fin_sub fin sf) with e|⟨j,lj⟩
  · exact e.symm ▸ base
  exact Classical.byContradiction fun h => min _ (sk _ lj.1)
    ((hB _).mpr ⟨sf _ lj.1,s,sf,lj,h⟩)

end
end IU11121.Spectra.FreshRows
