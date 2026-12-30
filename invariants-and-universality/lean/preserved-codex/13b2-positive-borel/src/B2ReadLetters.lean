import B2LetterBank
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

def readLetters (V : ZFCModel.{0}) (A D h x f : V.obj) :=
  ∀ i k u, V.atPair h i k → V.atPair f i u →
    (V.mem i x ↔ V.mem k A) ∧ V.atPair D k u

theorem letterBank.encode (p : letterBank V γ κ A D)
    (m : V.Map f n κ) (x : V.obj) : ∃ h, V.Map h n γ ∧ readLetters V A D h x f := by
  obtain ⟨_,r⟩ := V.relate n γ (push f (push x (push A (V.env D)))) (fun s =>
    (V.mem (s 0) (s 3) ↔ V.mem (s 1) (s 4)) ∧
    ∀ u, V.atPair (s 2) (s 0) u → V.atPair (s 5) (s 1) u) (by sets16410)
  obtain ⟨h,t,z⟩ := select r (by
    intro i w
    obtain ⟨k,u,g,l⟩ := p.hit _ (m.2 _ w).1 (V.mem i x)
    exact ⟨_,u,l.symm,fun _ a => map_at m a ▸ g⟩)
  refine ⟨_,t,?_⟩
  intro i k u e a
  rw [←map_at t e]
  have s := z _ (pair_domain t e).1
  exact ⟨s.1,s.2 _ a⟩

theorem letterBank.decode (p : letterBank V γ κ A D)
    (m : V.Map H n γ) : ∃ x f, V.sub x n ∧ V.Map f n κ ∧ readLetters V A D H x f := by
  obtain ⟨x,c⟩ := V.cut n (push H (V.env A)) (fun s =>
    ∃ k, V.atPair (s 1) (s 0) k ∧ V.mem k (s 2)) (by sets16410)
  obtain ⟨_,r⟩ := V.relate n κ (push H (V.env D)) (fun s =>
    ∃ k, V.atPair (s 2) (s 0) k ∧ V.atPair (s 3) k (s 1)) (by sets16410)
  obtain ⟨f,t,z⟩ := select r (by
    intro i w
    obtain ⟨u,g⟩ := m.2 _ w
    obtain ⟨d,e⟩ := p.values.2 _ u
    exact ⟨_,d,_,g,e⟩)
  refine ⟨x,f,fun _ u => ((c _).mp u).1,t,?_⟩
  intro i k u e a
  have w := (pair_domain m e).1
  obtain ⟨j,b,l⟩ := z _ w
  refine ⟨(c _).trans ⟨?_,fun q => ⟨w,k,e,q⟩⟩,?_⟩
  · rintro ⟨_,v,d,q⟩
    exact ((map_at m d).symm.trans (map_at m e)) ▸ q
  change V.atPair H i j at b
  rw [←map_at t a,←map_at m e,map_at m b]
  exact l

theorem readLetters.stable (p : letterBank V γ κ A D)
    (h : readLetters V A D H x f) (g : readLetters V A D G y F)
    (m : V.Map H n γ) (l : V.Map f n κ) (t : V.Map G j γ) (w : V.Map F j κ)
    (a : V.mem i n) (b : V.mem i j) (e : V.app H i = V.app G i) :
    (V.mem i x ↔ V.mem i y) ∧ V.app f i = V.app F i := by
  obtain ⟨v,c⟩ := h _ _ _ (m.2 _ a).2 (l.2 _ a).2
  obtain ⟨d,u⟩ := g _ _ _ (t.2 _ b).2 (w.2 _ b).2
  rw [e] at v c
  exact ⟨v.trans d.symm,(map_at p.values c).symm.trans (map_at p.values u)⟩

end IU13B2.Dyadic.InternalTree.Loom
