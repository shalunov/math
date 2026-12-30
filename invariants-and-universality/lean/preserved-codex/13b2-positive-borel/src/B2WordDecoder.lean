import B2GraphTree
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

theorem markedDefines.collects {d : Formula} (xc : sharpLiteralConstructible V B x)
    (p : ∀ z, sharpLiteralConstructible V B z → (V.mem z x ↔ sharpSat V B (push z s) d)) :
    markedDefines V B s (collectSlot d) x := by
  refine ⟨xc,?_⟩
  intro y yc
  have eq (z) (zc : sharpLiteralConstructible V B z) :
      sharpSat V B (push z (push y s)) (sharpFIff (.mem 0 1) (sharpRename (push 0 (fun i => i+2)) d)) ↔
      (V.mem z y ↔ V.mem z x) := by
    have q : push z (push y s) ∘ push 0 (fun i => i+2) = push z s := by
      funext n
      cases n <;> rfl
    refine (sharp_sat_iff _ _ _).trans (iff_congr Iff.rfl ?_)
    exact (sharp_class_rename _ _ _ _ _).trans (by rw [q]; exact (p _ zc).symm)
  have tr := sharp_literal_constructible_transitive V B
  constructor
  · intro a
    apply V.laws.ext
    intro z
    have r zc := (eq z zc).mp (a z zc)
    exact ⟨fun b => (r (tr _ _ yc b)).mp b,fun b => (r (tr _ _ xc b)).mpr b⟩
  intro a z zc
  exact (eq _ zc).mpr (by rw [a])

def spellRow {X : Type} (n ω m κ F γ f z : X) :=
  push n (push ω (push m (push κ (push F (push γ (push f (fun _ => z)))))))

def spellCode : SharpBoundedFormula :=
  .someMem 1 (.someMem 3 (.someMem 5 (.someMem 7 (.someMem 9 (.someMem 11
    ((sharpBAtPair 13 5 1).and ((sharpBOrdered 1 4 3).and
      ((sharpBAtPair 14 3 2).and ((sharpBOrdered 0 4 2).and (sharpBOrdered 6 5 0))))))))))

theorem spelled.decode (l : V.Product V.omega m F) (g : V.Product V.omega κ γ)
    (p : V.Map f n F) (q : V.Map z m κ) (u : V.Map w n ξ) (d : spelled V f z w) (x : V.obj) :
    V.mem x w ↔ spellCode.sat V (push x (spellRow n V.omega m κ F γ f z)) := by
  simp only [spellRow,spellCode,SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bat_pair_sat,sharp_bordered_sat,push]
  constructor
  · intro a
    obtain ⟨i,b,rfl⟩ := u.1 _ a
    obtain ⟨j,r,v,t,e⟩ := (l _).mp (p.2 _ b).1
    have y : V.atPair f i (V.ordered j r) := e ▸ (p.2 _ b).2
    have k := q.2 _ t
    rw [map_at u (d _ _ _ _ y k.2)]
    exact ⟨i,b,j,v,r,t,_,k.1,_,(product_entry l _ _).mpr ⟨v,t⟩,_,
      (product_entry g _ _).mpr ⟨v,k.1⟩,y,rfl,k.2,rfl,rfl⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,u,rfl,v,rfl,rfl⟩
  exact d _ _ _ _ u v


end IU13B2.Dyadic.InternalTree.Loom
