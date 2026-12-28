import IU4102NativeCenterPrefix
import IU4102RawPrefixSplice
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o e N X p k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₁ M M' Y Y' A B d : V}

/-- The cutoff is an ordinal and may exceed the diagram height.
Above the active three rows the two tails can be replaced independently. -/
theorem TypedPair.highHybrid (H : ZF V) (hl : ord l)
    (chart : PhysicalChart w a I z o N X p) (kl : k ∈ l) (il : i ∈ l) (jl : j ∈ l)
    (xy₀ : Y₀ ∈ X) (xy₁ : Y₁ ∈ X) (xm : M ∈ X) (xn : M' ∈ X)
    (typed' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₁) :
    ∃ Z₀ Z₁, Z₀ ∈ X ∧ Z₁ ∈ X ∧ TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Z₀ Z₁ ∧
      RawBelow Y₀ Z₀ l ∧ RawBelow Y₁ Z₁ l ∧ RawAfter a M Z₀ l ∧ RawAfter a M' Z₁ l := by
  have splice {D T : V} (dx : D ∈ X) (tx : T ∈ X) :
      ∃ U, U ∈ X ∧ RawBelow D U l ∧ RawAfter a T U l ∧ ThroughRows k i j D U := by
    have raw := (chart.space D).mp dx
    obtain ⟨U,ru,read⟩ := actualRawPrefixSplice (u := l) H raw ((chart.space T).mp tx)
    have pre : RawBelow D U l := by
      intro r rl f
      by_cases ra : r ∈ a
      · exact (rawSplicePrefix read r ra rl f).symm
      exact iff_of_false (fun h => ra (typed raw.family h).1) (fun h => ra (typed ru.family h).1)
    refine ⟨U,(chart.space _).mpr ru,pre,fun r ra rl f => (rawSpliceTail read r ra rl f).symm,?_⟩
    intro r active
    apply pre
    rcases active with rfl|rfl|rfl
    · exact kl
    · exact il
    exact jl
  obtain ⟨Z₀,z₀,pre₀,out₀,rows₀⟩ := splice xy₀ xm
  obtain ⟨Z₁,z₁,pre₁,out₁,rows₁⟩ := splice xy₁ xn
  have common : RawBelow Z₀ Z₁ k := by
    intro r rk f
    have rl := hl.1 k kl r rk
    exact (pre₀ _ rl f).symm.trans ((typed'.1 _ rk f).trans (pre₁ _ rl f))
  exact ⟨Z₀,Z₁,z₀,z₁,typed'.withNewCommonPrefix rows₀ rows₁ common,pre₀,pre₁,out₀,out₁⟩

/-- Each observed position is read entirely from the lower or the
upper pair, including the full digit test on a limit row. -/
theorem PhysicalChart.hybridNear (_H : ZF V) (bank : ColumnBank w a I z o e N)
    (_chart : PhysicalChart w a I z o N X p) (_ax : A ∈ X) (_bx : B ∈ X)
    (pre : RawBelow Y A l) (post : RawAfter a M A l)
    (pre' : RawBelow Y' B l) (post' : RawAfter a M' B l)
    (nearLower : Near w I z o N d Y Y') (nearUpper : Near w I z o N d M M') :
    Near w I z o N d A B := by
  intro q r m n u v qd pos mu mv
  by_cases rl : r ∈ l
  · exact nearLower q r m n u v qd pos ((relReplace (pre _ rl) m u).mpr mu)
      ((relReplace (pre' _ rl) m v).mpr mv)
  have ra := (pos.extent bank).2.1
  exact nearUpper q r m n u v qd pos ((relReplace (post _ ra rl) m u).mpr mu)
    ((relReplace (post' _ ra rl) m v).mpr mv)

#print axioms TypedPair.highHybrid
#print axioms PhysicalChart.hybridNear
end IU4102.Native
