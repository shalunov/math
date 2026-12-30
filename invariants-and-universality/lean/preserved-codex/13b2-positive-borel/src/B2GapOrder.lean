import B2FixedPairTruth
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

def forcingZone (M : Presentation O) (γ T U X Z : V.obj) :=
  ∀ p, V.mem p Z ↔ ∃ a b, V.mem a X ∧ V.mem b X ∧ forcesGap M γ T U a b p

theorem forcingZone.obtain (M : Presentation O) (γ T U X : V.obj) :
    ∃ Z, forcingZone M γ T U X Z := by
  let idx := push 5 (push 6 (push 7 (push 8 (push 1 (fun _ => 0)))))
  obtain ⟨Z,z⟩ := V.cut M.carrier (push M.edges (push X (push (oldLabel M V.omega)
      (push (oldLabel M γ) (push (oldLabel M T) (V.env (oldLabel M U)))))))
    (fun s => ∃ a b, V.mem a (s 2) ∧ V.mem b (s 2) ∧ Interpret V (s 1)
      (fun i => push b (push a s) (idx i)) failureLanguage (s 0))
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both (ZFCModel.D.atom V 1 4)
      apply ZFCModel.D.both (ZFCModel.D.atom V 0 4)
      refine (dInterpret V failureLanguage 3 2 idx).congr ?_
      intro s
      have u : push (s 0) (push (s 1) (fun i => s ((i+1)+1))) = s := by
        funext i
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
      change _ ↔ Interpret V (s 3) (fun i => push (s 0) (push (s 1)
        (fun k => s ((k+1)+1))) (idx i)) failureLanguage (s 2)
      rw [u])
  refine ⟨Z,fun p => ?_⟩
  let env := push p (push M.edges (push X (push (oldLabel M V.omega)
    (push (oldLabel M γ) (push (oldLabel M T) (V.env (oldLabel M U)))))))
  have e (a b : V.obj) :
      (fun i => push b (push a env) (idx i)) = failureNames M γ T U a b := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i => cases i <;> rfl
  rw [z]
  change V.mem p M.carrier ∧ (∃ a b, V.mem a X ∧ V.mem b X ∧ Interpret V M.edges
    (fun i => push b (push a env) (idx i)) failureLanguage p) ↔ _
  constructor
  · rintro ⟨k,a,b,s,t,r⟩
    rw [e] at r
    have w := (M.valid _).mp k
    exact ⟨a,b,s,t,w,(interpret_iff M _ _ w).mp r⟩
  rintro ⟨a,b,s,t,w,r⟩
  refine ⟨(M.valid _).mpr w,a,b,s,t,?_⟩
  rw [e]
  exact (interpret_iff M _ _ w).mpr r

theorem forcingZone.down (h : forcingZone M γ T U X Z) (p : V.mem a Z)
    (v : IU11121.Forcing.Refines O b a) : V.mem b Z := by
  obtain ⟨i,j,s,t,_,r⟩ := (h _).mp p
  exact (h _).mpr ⟨i,j,s,t,v.1,IU11121.Forcing.monotone _ _ _ r v⟩

end IU13B2.Dyadic.InternalTree.Loom
