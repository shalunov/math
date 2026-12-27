import IUActualSurvivalCompare
import IUActualSurvivalTransfer

/-! Point recognition by a finite two-place syntax test over actual sets. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Ambient
open FirstOrder FirstOrder.Language Relative Inside CutTemplate Mark IUActualGroundForcing
open scoped Ordinal
universe u

variable {I J : Type}
attribute [local instance] structureOnX

theorem World.stages (W : World.{u}) (D : W.X) : Stages W.X W.θ D.val :=
  fun _ hi => (W.boundedFor D hi).2.1

theorem World.ordinal_iff (W : World.{u}) (a : W.X) :
    a.val.IsOrdinal ↔ ∃ j < W.θ, a.val = j.toZFSet := by
  constructor
  · intro h
    exact ⟨_,(W.ord _).mp (h.toZFSet_rank_eq.symm ▸ a.prop),h.toZFSet_rank_eq.symm⟩
  · rintro ⟨_,_,e⟩
    rw [e]
    exact ZFSet.isOrdinal_toZFSet _

def Stage (W : World.{u}) (D a E : W.X) :=
  ∃ i < W.θ, a.val = i.toZFSet ∧ E.val = levels D.val i

theorem DP.stage (D a E : I) : DP.{u} (I := I) (fun W v => Stage W (v D) (v a) (v E)) := by
  refine ⟨stageValueFor.{u}.relabel ![E,a,D],fun W v => ?_⟩
  rw [Formula.realize_relabel,Relative.Internal.map_three]
  exact W.stageValueFor_iff _ _ _

def ClassOf (D K f t : I) (W : World.{u}) (v : Val I W) :=
  described W.θ (v D).val (v K).val (v f).val (v t).val

theorem DP.point (D K f t z : I) :
    DP.{u} (I := I) (fun W v => ClassOf D K f t W v (v z).val) := by
  let r : I → I ⊕ Fin 3 := Sum.inl
  have a := DF.var.{u} (I := I)
  have w := DF.var.{u} (I := I ⊕ Fin 3)
  have arg (i : ℕ) (p : I) :=
    (((DF.num 0).pair (DF.num i)).pair (w (r p))).mem (w (.inr 2))
  have sat := DP.holdsFor (w (.inr 1)) (DF.num 2) (DF.num 0) (w (r f)) (w (.inr 2)) (w (r D))
  have check := (DP.stage.{u} (r D) (.inr 0) (.inr 1)).and
    (sat.and ((arg 0 z).and (arg 1 K)))
  apply ((DP.ordinal (a z)).and (((a t).mem (a z)).and check.exs)).congr
  intro W v
  refine and_congr (W.ordinal_iff _) (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨u,⟨i,hi,_,hE⟩,s,hz,hk⟩
    obtain ⟨φ,j,l,ec,ev,ok⟩ :=
      (W.holdsFor_iff (v D) (u 1).prop (u 2).prop (m := 2) (k := 0) (c := (v f).val)).mp s
    have val0 : (j 0).val = (v z).val :=
      (env_read j l (.inl 0) _).mp (ev ▸ (show ZFSet.pair (freeKey 0) (v z).val ∈ (u 2).val from hz))
    have val1 : (j 1).val = (v K).val :=
      (env_read j l (.inl 1) _).mp (ev ▸ (show ZFSet.pair (freeKey 1) (v K).val ∈ (u 2).val from hk))
    rw [Unique.eq_default l] at ok
    refine ⟨i,hi,φ,ec,?_⟩
    change (u 1).val = levels (v D).val i at hE
    rw [←hE]
    exact ⟨j,val0,val1,ok⟩
  · rintro ⟨i,hi,φ,ec,j,hz,hk,ok⟩
    have hE := W.stages (v D) i hi
    let l : Fin 0 → ↥(levels (v D).val i) := default
    refine ⟨![⟨_,W.index_mem hi⟩,⟨_,hE⟩,⟨_,W.env_mem hE j l⟩],⟨i,hi,rfl,rfl⟩,?_,?_,?_⟩
    · exact (W.holdsFor_iff (v D) hE (W.env_mem hE j l) (m := 2) (k := 0)).mpr
        ⟨φ,j,l,ec,rfl,ok⟩
    · exact (env_read j l (.inl 0) _).mpr hz
    · exact (env_read j l (.inl 1) _).mpr hk

theorem class_test (D K f t : I) : ClassTest (ClassOf.{u} D K f t) :=
  fun ρ i => DP.point (ρ D) (ρ K) (ρ f) (ρ t) i

end Ambient

end IU.CardinalFoundation.Survival
