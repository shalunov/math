import B2HeightDense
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

noncomputable def prefixLanguage : Formula := (sliceFO 2 1 0).choose

def prefixAt (V : ZFCModel.{0}) (C₀ E b p n a : V.obj) :=
  ∃ u v, Checked V C₀ n u ∧ Checked V C₀ a v ∧
    Interpret V E (push v (push u (V.env b))) prefixLanguage p

def fixesPrefix (M : Presentation O) (b p n a : V.obj) :=
  prefixAt V M.carrier M.edges b p n a

theorem prefixAt.definable (C₀ E b p n a : Nat) :
    V.D (fun s => prefixAt V (s C₀) (s E) (s b) (s p) (s n) (s a)) := by
  unfold prefixAt
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.both (dChecked _ _ _ _)
  apply ZFCModel.D.both (dChecked _ _ _ _)
  let idx : Nat → Nat := push 0 (push 1 (fun _ => b+2))
  refine (dInterpret V prefixLanguage (E+2) (p+2) idx).congr ?_
  intro s
  have eq : (fun i => s (idx i)) = push (s 0) (push (s 1) (V.env (s (b+2)))) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [eq]

theorem fixesPrefix.truth (M : Presentation O) (g : Generic O S) :
    takeBits (extension M g) (g.name b) (check M g n) (check M g a) ↔
      ∃ p ∈ S, fixesPrefix M b p n a := by
  have read (u v) (k : Checked V M.carrier n u) (e : Checked V M.carrier a v) :
      takeBits (extension M g) (g.name b) (check M g n) (check M g a) ↔
      ∃ p ∈ S, Interpret V M.edges (push v (push u (V.env b))) prefixLanguage p := by
    let s' := push v (push u (V.env b))
    have t := ((sliceFO 2 1 0).choose_spec (extension M g)
      (g.name ∘ s')).symm.trans (satisfaction M g prefixLanguage s')
    simp only [s',Function.comp,push,ZFCModel.env,← check_eq M g k,← check_eq M g e] at t
    exact t
  constructor
  · intro h
    obtain ⟨u,k⟩ := labels_total V M.carrier n
    obtain ⟨v,e⟩ := labels_total V M.carrier a
    obtain ⟨p,l,d⟩ := (read u v k e).mp h
    exact ⟨p,l,u,v,k,e,d⟩
  rintro ⟨p,l,u,v,k,e,d⟩
  exact (read u v k e).mpr ⟨p,l,d⟩

theorem fixesPrefix.down (h : fixesPrefix M b p n a)
    (k : IU11121.Forcing.Refines O q p) : fixesPrefix M b q n a := by
  obtain ⟨u,v,t,r,d⟩ := h
  exact ⟨u,v,t,r,(interpret_iff M _ _ k.1).mpr (IU11121.Forcing.monotone _ _ _
    ((interpret_iff M _ _ k.2.1).mp d) k)⟩

theorem fixesPrefix.dense [Countable V.obj] (M : Presentation O) (b : V.obj)
    (u : V.mem i V.omega) (l : O.valid q) :
    ∃ r a, IU11121.Forcing.Refines O r q ∧ fixesPrefix M b r i a := by
  obtain ⟨_,g,d⟩ := generate O l
  obtain ⟨a,_,v,_⟩ := windowWord (checkInclusion M g) (g.name b) u
  obtain ⟨s₁,t,c⟩ := (fixesPrefix.truth M g).mp v
  obtain ⟨r,_,h,k⟩ := g.directed _ d _ t
  exact ⟨r,a,h,c.down k⟩

end IU13B2.Dyadic.InternalTree.Loom
