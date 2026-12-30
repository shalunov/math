import B2TwinCodes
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

def symbolTape (V : ZFCModel.{0}) (D W f : V.obj) :=
  ∀ i u v, V.atPair W i u → V.atPair f i v → V.atPair D u v

theorem symbolTape.make (d : V.Map D ξ κ) (w : V.Map W n ξ) :
    ∃ f, V.Map f n κ ∧ symbolTape V D W f := by
  obtain ⟨_,r⟩ := V.relate n κ (push W (V.env D))
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ V.atPair (s 3) z (s 1)) (by sets16410)
  obtain ⟨f,m,h⟩ := select r (by
    intro i t
    obtain ⟨a,b⟩ := w.2 _ t
    exact ⟨_,(d.2 _ a).1,_,b,(d.2 _ a).2⟩)
  refine ⟨f,m,fun i u v p q => ?_⟩
  obtain ⟨z,s,t⟩ := h _ (pair_domain w p).1
  change V.atPair W i z at s
  change V.atPair D z (V.app f i) at t
  rw [← map_at w p,map_at w s,← map_at m q]
  exact t

theorem twinBank.join (b : twinBank V κ γ ξ D₀ D₁)
    (m : V.Map f n κ) (t : V.Map H n γ) :
    ∃ W, V.Map W n ξ ∧ symbolTape V D₀ W f ∧ symbolTape V D₁ W H := by
  obtain ⟨_,r⟩ := V.relate n ξ (push f (push H (push D₀ (V.env D₁))))
    (fun s => (∀ u, V.atPair (s 2) (s 0) u → V.atPair (s 4) (s 1) u) ∧
      ∀ v, V.atPair (s 3) (s 0) v → V.atPair (s 5) (s 1) v) (by sets16410)
  obtain ⟨W,w,h⟩ := select r (by
    intro i z
    obtain ⟨k,p,l,q⟩ := b.full _ _ (m.2 _ z).1 (t.2 _ z).1
    exact ⟨k,p,fun _ a => (congrArg (V.atPair D₀ k) (map_at m a)).mp l,
      fun _ a => (congrArg (V.atPair D₁ k) (map_at t a)).mp q⟩)
  refine ⟨W,w,fun i u v p q => ?_,fun i u v p q => ?_⟩
  · rw [← map_at w p]
    exact (h _ (pair_domain w p).1).1 _ q
  rw [← map_at w p]
  exact (h _ (pair_domain w p).1).2 _ q

theorem symbolTape.narrow (h : symbolTape V D W f) (s : V.sub w₁ W) (v : V.sub f₁ f) :
    symbolTape V D w₁ f₁ := fun i u a b l => h i u a (s _ b) (v _ l)

theorem symbolTape.recognize (h : symbolTape V D W f) (t : symbolTape V D w₁ f₁)
    (d : V.Map D ξ κ) (m : V.Map f V.omega κ) (p : V.Map f₁ n γ)
    (s : V.sub w₁ W) (v : V.Map w₁ n ξ) (l : V.mem n V.omega) : V.sub f₁ f := by
  intro z q
  obtain ⟨i,a,rfl⟩ := p.1 _ q
  have e := (v.2 i a).2
  have r := (m.2 i (V.omega_ord.1 _ l _ a)).2
  have y := h _ _ _ (s _ e) r
  have b := t _ _ _ e (p.2 _ a).2
  rw [(map_at d b).symm.trans (map_at d y)]
  exact r

end IU13B2.Dyadic.InternalTree.Loom
