import WBlocks
import WLowerARank

universe u v
namespace Width

/-- The composite of a purported embedding with the quotient map preserves the
product, and any element in its kernel annihilates the guest. The nonzero
active diagonal forbids even this weaker kind of map to the base. -/
theorem alg_obstruction {k A I : Type u} [Field k] [AddCommGroup A] [Module k A] [Infinite I]
    {m : A →ₗ[k] A →ₗ[k] A} (d : AlgDiag m I)
    {Q : Type v} [AddCommGroup Q] [Module k Q] {q : Q →ₗ[k] Q →ₗ[k] Q}
    (D : SmallBase q I) (f : A →ₗ[k] Q)
    (fm : ∀ x y, f (m x y) = q (f x) (f y))
    (fk : ∀ x, f x = 0 → ∀ y, m x y = 0) : False := by
  obtain ⟨X, Y, w, t, diag, off, move⟩ := d
  obtain ⟨nil, _, J, B, g, b, gen, del, small⟩ := D
  obtain ⟨T, hT⟩ := Block.diagonal_support nil gen del (fun i => f (X i)) (fun i => f (Y i))
    (show f w ≠ 0 from fun hw => move (fk w hw t))
    (fun i => by rw [← fm, diag]) (fun i j h => by rw [← fm, off i j h, map_zero])
  exact (small_blocks small T).not_ge hT

end Width
