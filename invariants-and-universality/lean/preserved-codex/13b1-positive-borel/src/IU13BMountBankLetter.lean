import IU13BMountBankCongr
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


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem Book.letter (b : Book M X Y m U V K) (i j : Nat) (a : i < 8) (d : j < 8) (e : Prop) :
    Wrote b (Emb.test M i j e) (Emb.test M i j e) := by
  have hi := num_lt M (lt_of_lt_of_le a b.high)
  have hj := num_lt M (lt_of_lt_of_le d b.high)
  obtain ⟨D,u⟩ := atom_set b.left hi hj e
  obtain ⟨E,v⟩ := atom_set b.right hi hj e
  refine ⟨_,_,atomic hi hj u,atomic hi hj v,b.closed.atoms _ _ hi hj _ _ ?_⟩
  by_cases t : e
  · rw [eq_true t] at u v
    exact .inl ⟨u,v⟩
  rw [eq_false t] at u v
  exact .inr ⟨u,v⟩

theorem Book.eqAt (b : Book M X Y m U V K) (i j : Nat) (a : i < 8) (d : j < 8) :
    Wrote b (fun _ v => v i = v j) (fun _ v => v i = v j) :=
  (b.letter i j a d True).congr (by intro v _; simp [Emb.test]) (by intro v _; simp [Emb.test])

theorem Book.memAt (b : Book M X Y m U V K) (i j : Nat) (a : i < 8) (d : j < 8) :
    Wrote b (fun _ v => M.mem (v i) (v j)) (fun _ v => M.mem (v i) (v j)) :=
  (b.letter i j a d False).congr (by intro v _; simp [Emb.test]) (by intro v _; simp [Emb.test])

theorem Wrote.toSlot {i j : Nat} {p q : M.obj → Prop}
    (s : Wrote b₀ (fun _ v => p (v i)) (fun _ v => q (v i))) (a : i < 8) (d : j < 8)
    (ne : j ≠ i) : Wrote b₀ (fun _ v => p (v j)) (fun _ v => q (v j)) := by
  apply ((s.and (b₀.eqAt i j a d)).some i a).congr
  all_goals
    intro v at'
    simp only [Function.update_self,Function.update_of_ne ne]
    exact ⟨fun ⟨_,_,h,e⟩ => e ▸ h,fun h => ⟨_,at' _ d,h,rfl⟩⟩

end Bank
end IU13B1.Neeman
