import IU4102NativeCenterPrefix
import IU4102MatchOpen
import IU4102RawPrefixSplice
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ s Y Z d X' : V}

/-- A nearby new common prefix is compatible with the current input
word. Both suffixes are retained literally, starting with the split
row and continuing through every rank of the original diagram. -/
theorem OpenTypedChart.reprefix (H : ZF V) (ha : ord a)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (sy : val V₀ s Y) (sz : val V₁ s Z) (dw : d ∈ w)
    (xx : X' ∈ X) (near : Near w I z o N d Y X') :
    ∃ s' Y' Z', maps s' w w ∧ SameWord s s' d ∧ val V₀ s' Y' ∧ val V₁ s' Z' ∧
      RawBelow X' Y' k ∧ RawBelow X' Z' k ∧ RawAfter a Y Y' k ∧ RawAfter a Z Z' k := by
  obtain ⟨yx,zx,old⟩ := (full.exactRange Y Z).mp ⟨s,sy,sz⟩
  have ni : i ∉ k := fun ik => noSelfMem H k ((ordMember ha ka).1 i ik k (succMem ki))
  have nj : j ∉ k := fun jk => ni ((ordMember ha ka).1 j jk i (succMem ij))
  have change (D : V) (dx : D ∈ X) (pre : RawBelow Y D k) :
      ∃ D', D' ∈ X ∧ RawBelow X' D' k ∧ RawAfter a D D' k ∧
        ThroughRows k i j D D' ∧ Near w I z o N d D D' := by
    have raw := (chart.space _).mp dx
    obtain ⟨D',raw',read⟩ := actualRawPrefixSplice (u := k) H ((chart.space _).mp xx) raw
    have head : RawBelow X' D' k :=
      fun r rk f => (rawSplicePrefix read r (ha.1 _ ka _ rk) rk f).symm
    have tail' (r : V) (rk : r ∉ k) (f : V) : val D r f ↔ val D' r f := by
      by_cases ra : r ∈ a
      · exact (rawSpliceTail read r ra rk f).symm
      exact iff_of_false (fun h => ra (typed raw.family h).1) (fun h => ra (typed raw'.family h).1)
    refine ⟨D',(chart.space _).mpr raw',head,fun r _ rk => tail' r rk,?_,?_⟩
    · intro r active
      apply tail'
      rcases active with rfl|rfl|rfl
      · exact noSelfMem H _
      · exact ni
      exact nj
    intro q r m n u v qd pos mu mv
    by_cases rk : r ∈ k
    · exact near q r m n u v qd pos ((relReplace (pre r rk) m u).mpr mu)
        ((relReplace (head r rk) m v).mpr mv)
    cases raw'.cellUnique ((relReplace (tail' r rk) m u).mp mu) mv
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨Y',y'x,hy,ty,ay,ny⟩ := change Y yx (fun _ _ _ => Iff.rfl)
  obtain ⟨Z',z'x,hz,tz,az,nz⟩ := change Z zx old.1
  have fresh := old.withNewCommonPrefix ay az (fun r rk f => (hy r rk f).symm.trans (hz r rk f))
  obtain ⟨s',gs,eq,sy',sz'⟩ := full.reopen _ _ _ _ _ _ sy sz y'x z'x fresh dw ny nz
  exact ⟨s',Y',Z',gs,eq,sy',sz',hy,hz,ty,tz⟩

#print axioms OpenTypedChart.reprefix
end IU4102.Native
