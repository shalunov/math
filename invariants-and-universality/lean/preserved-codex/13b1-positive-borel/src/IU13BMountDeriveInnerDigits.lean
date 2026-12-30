import IU13BMountDeriveLabel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}

/-- No absoluteness of the cardinality of the target image is used. -/
theorem inside_digits (o : M.Ordinal κ) (q : M.sub ρ κ) (h : Inaccessible M ρ)
    (p : SmallDigits M κ l r) (al : M.mem a ρ) (bl : M.mem b ρ) :
    ∃ d, M.mem d ρ ∧ M.atPair l d a ∧ M.atPair r d b := by
  obtain ⟨m,mr,am,bm⟩ := room_two h al bl
  obtain ⟨d,dk,la,rb,w⟩ := p _ (q _ mr) _ am _ bm
  refine ⟨d,?_,la,rb⟩
  apply Classical.byContradiction
  intro no
  have rd : M.sub ρ d := by
    intro t tr
    rcases o.2.2 _ _ (q _ tr) dk with e|e|e
    · exact False.elim (no (e ▸ tr))
    · exact e
    · exact False.elim (no (h.1.1.1 _ tr _ e))
  obtain ⟨I,sq⟩ := M.cartesian m m
  obtain ⟨R,qR⟩ := M.relate ρ I (push l (push r (M.env d)))
    (fun s => ∃ x y, s 1 = M.ordered x y ∧ M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) (s 0) y ∧
      ∀ u, M.mem u (s 4) → M.atPair (s 2) u x → M.atPair (s 3) u y → s 0 = u) (by sets16410)
  apply little_square h mr sq
  apply disjoint_codes qR
  · intro t tr
    obtain ⟨x,xm,y,ym,lx,ry,inv⟩ := w _ (rd _ tr)
    exact ⟨_,(sq _).mpr ⟨_,_,xm,ym,rfl⟩,x,y,rfl,lx,ry,inv⟩
  rintro t u z _ ur _ ⟨x,y,e,_,_,inv⟩ ⟨a',b',f,lu,ru,_⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (e.symm.trans f)
  exact inv _ (rd _ ur) lu ru

end Derived
end IU13B1.Neeman
