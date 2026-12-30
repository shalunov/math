import B2OwnIndexAtom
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

theorem markQuery.test (p : markQuery G φ e k) (q : SharpEMReads G U B E D I T R W)
    (m : V.Map f V.omega U) :
    V.atPair T (sharpProgramCode V e k 1) f ↔ (V.mem (V.app f V.empty) B →
      sharpClassSat V.mem (fun x => V.mem x U) (sharpEMLookup V f) φ) := by
  have u := p.internal (h₀ := 1) (ψ := .imp .bot φ) (by simp [sharpFormulaNodes]) (by decide)
  rw [q.step _ _ (p.code _) m]
  have t := imp_congr (p.mark q m) (sharp_actual_em_ordinary_sound q p.body f m)
  simp only [sharpEMClause,sharpAtomic,u.eqL,u.memL,u.noMark,u.left,u.right,u.body,
    sharpFormulaReads,sharpFormulaSize,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  simp [p.code]
  exact t

theorem markQuery.sound (p : markQuery G φ e k) (q : SharpEMReads G U B E D I T R W)
    (z : sharpEMTicketFrame V B U G.C E T) (m : V.Map f V.omega U) :
    V.atPair T (sharpProgramCode V e k 0) f ↔ ∀ x, V.mem x U → V.mem x B →
      sharpClassSat V.mem (fun y => V.mem y U) (push x (sharpEMLookup V f)) φ := by
  have u := p.internal (sharp_formula_node_root 0 _) (by decide)
  have b : V.atPair G.Bdy (sharpProgramCode V e k 0) (sharpProgramCode V e k 1) :=
    (u.body _).mpr ⟨1,by simp [sharpFormulaReads],rfl⟩
  rw [sharp_actual_em_quantifier_clause G z (p.code _) (p.code _) b m]
  have eq (x g) (a : V.Map g V.omega U) (v : sharpAssignmentPush V f g x) :
      sharpEMLookup V g = push x (sharpEMLookup V f) := by
    funext i
    cases i with
    | zero => exact map_at a v.1
    | succ n => exact map_at a (v.2 _ _ _ (sharp_tag_natural V n) rfl (m.2 _ (sharp_tag_natural V n)).2)
  constructor
  · intro h x r
    obtain ⟨g,a,v,l⟩ := h _ r
    have d := (p.test q a).mp l
    rwa [map_at a v.1,eq _ _ a v] at d
  intro h x r
  obtain ⟨g,a,v⟩ := sharp_assignment_push_exists r m
  refine ⟨g,a,v,(p.test q a).mpr ?_⟩
  rw [map_at a v.1,eq _ _ a v]
  exact h _ r

end IU13B2.Dyadic.InternalTree.Loom
