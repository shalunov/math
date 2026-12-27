module

public import Symbolic

/-!
The finite rule for every countable solvable group whose subgroups
are finitely generated. Induct on derived length, taking the last
abelian term as the horizontal group at each successor step.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

universe u

theorem rulesByLength (n : ℕ) (G : Type u) [Group G] [Countable G]
    (fg : MaxGroups G) (len : derivedSeries G n = ⊥) : AllRules G := by
  induction n generalizing G with
  | zero =>
    rw [derivedSeries_zero] at len
    have sub (x : G) : x = 1 :=
      Subgroup.mem_bot.mp (len.le (Subgroup.mem_top x))
    intro C _
    refine ⟨1,fun U _ =>
      ⟨⟨∅,1,1,finite_empty,notMem_empty _,(Test.unit G).fin,(Test.unit G).one,
        (Test.unit G).fin,(Test.unit G).one,fun _ => 0,fun _ _ _ => rfl,?_⟩⟩⟩
    exact fun _ _ _ p _ => mem_one.mpr (sub p)
  | succ n ih =>
    let K := derivedSeries G n
    have : K.Normal := derivedSeries_normal G n
    have : IsMulCommutative K :=
      Subgroup.commutator_self_eq_bot_iff.mp ((derivedSeries_succ G n).symm.trans len)
    let π := QuotientGroup.mk' K
    have surj := QuotientGroup.mk'_surjective K
    have : Countable (G ⧸ K) := surj.countable
    have shorter : derivedSeries (G ⧸ K) n = ⊥ := by
      rw [← map_derivedSeries_eq surj,(derivedSeries G n).map_eq_bot_iff,
        QuotientGroup.ker_mk']
    have rules := ih _ (maxQuotient fg K) shorter
    intro C fin
    obtain ⟨k,cover⟩ := (Model.alg C).extension π surj
      (QuotientGroup.ker_mk' K).symm (fg K) rules
    exact ⟨k,fun U hu => Model.extract hu (cover U hu)⟩

theorem polycyclicRules (G : Type u) [Group G] [Group.IsSolvable G] [Countable G]
    (fg : MaxGroups G) : HasRules G := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
  exact rulesByLength n G fg hn (Tags G) (fun _ => inferInstance)

end Weiss.Window
end
end
