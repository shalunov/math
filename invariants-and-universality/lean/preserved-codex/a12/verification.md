# Recorded verification for Appendix A.1.2

The original producer checked the twelve [exact source files](SHA256SUMS), 42,493 bytes total, with Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The producer reported matching all nine transitive dependency revisions.

| Producer check | Recorded result |
| --- | --- |
| Stock Lean with `--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` | All 12 sources exit 0 |
| Separate `leanchecker -v GH` | All 12 modules replayed, exit 0 |
| Axiom audit | All 67 public results pass, exit 0 |
| Terminal `GH.profile` | `propext`, `Classical.choice`, `Quot.sound` only |

Exact checked terminal type as reported by the producer:

```text
GH.profile.{u} {X : Type u} (G : SimpleGraph X) (K : GH.Exhaust G) [G.LocallyFinite] [MeasurableSpace X]
  [StandardBorelSpace X] (h : GH.Borels G K) :
  ∃ f,
    Measurable f ∧
      GH.Joint (GH.D f) ∧
        ∀ (s : ℕ),
          1 ≤ s →
            ∃ c,
              Measurable c ∧
                ∀ (x : GH.Par) (b : Bool × Bool) (v : X), {w | GH.F G s {z | z ∈ GH.D f x ∧ c (x, z) = b} v w}.Finite
```

The published sources are byte-identical to the original checked sources. These are the original terminal's recorded results, independently tied to the exact source files; they are not a new replay, or a copy of the complete original workspace logs.
