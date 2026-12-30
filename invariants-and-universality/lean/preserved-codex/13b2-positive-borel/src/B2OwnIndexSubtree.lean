import B2OwnIndexQuery
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {φ : Formula} {h₀ : Nat} {ψ : Formula}

theorem markQuery.internal (p : markQuery G φ e k)
    (u : (h₀,ψ) ∈ sharpFormulaNodes 0 (.all (.imp .bot φ))) (l : h₀ ≠ 2) :
    SharpEMOrdinaryNode G (sharpProgramCode V e k h₀)
      (fun j => ∃ n, (0,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpTag V n)
      (fun j => ∃ n, (1,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpTag V n)
      (fun j => ∃ n, (2,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpTag V n)
      (fun j => ∃ n, (3,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpTag V n)
      (fun j => ∃ n, (5,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpProgramCode V e k n)
      (fun j => ∃ n, (6,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpProgramCode V e k n)
      (fun j => ∃ n, (7,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpProgramCode V e k n) := by
  obtain ⟨_,_,el,er,ml,mr,mk,fl,fr,bd⟩ := G.literal
  have r := p.rest _ _ u l
  have c := p.code h₀
  have kid (i : Nat) (R : V.obj) (b : V.Rel G.C G.C R (sharpChildRead V (sharpTag V i))) (j) :=
    (sharp_program_child_read V _ i ψ r c b j).trans
      (show _ ↔ ∃ n, (i,h₀,n) ∈ sharpFormulaReads h₀ ψ ∧ j = sharpProgramCode V e k n from
        ⟨fun ⟨n,h,d,_⟩ => ⟨n,h,d⟩,fun ⟨n,h,d⟩ => ⟨n,h,d,d ▸ p.code n⟩⟩)
  refine ⟨c,sharp_program_atom_read V _ 0 ψ r c el,sharp_program_atom_read V _ 1 ψ r c er,
    sharp_program_atom_read V _ 2 ψ r c ml,sharp_program_atom_read V _ 3 ψ r c mr,?_,
    kid _ _ fl,kid _ _ fr,kid _ _ bd⟩
  intro j d
  have y := (sharp_program_atom_read V _ 4 ψ r c mk j).mp d
  cases ψ <;> simp [sharpFormulaReads] at y

theorem markQuery.body (p : markQuery G φ e k) :
    SharpEMOrdinaryCode G φ (sharpProgramCode V e k 3) := by
  have recu (ψ : Formula) (i : Nat)
      (u : (i,ψ) ∈ sharpFormulaNodes 0 (.all (.imp .bot φ))) (l : 3 ≤ i) :
      SharpEMOrdinaryCode G ψ (sharpProgramCode V e k i) := by
    induction ψ generalizing i with
    | eq a b => exact .eq (by simpa [sharpFormulaReads] using p.internal u (by omega))
    | mem a b => exact .mem (by simpa [sharpFormulaReads] using p.internal u (by omega))
    | bot => exact .bot (by simpa [sharpFormulaReads] using p.internal u (by omega))
    | imp a b ia ib =>
      obtain ⟨x,y⟩ := (sharp_formula_node_children _ _ _ _ u).1 _ _ rfl
      exact .imp (by simpa [sharpFormulaReads] using p.internal u (by omega)) (ia _ x (by omega)) (ib _ y (by omega))
    | all a ia =>
      have x := (sharp_formula_node_children _ _ _ _ u).2 _ rfl
      exact .all (by simpa [sharpFormulaReads] using p.internal u (by omega)) (ia _ x (by omega))
  exact recu φ 3 ((sharp_formula_node_children 0 (.all (.imp .bot φ)) 1 (.imp .bot φ)
    (by simp [sharpFormulaNodes])).1 _ _ rfl).2 (by decide)

end IU13B2.Dyadic.InternalTree.Loom
