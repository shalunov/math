import B2UnderThreshold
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

def readBank (V : ZFCModel.{0}) (T w : V.obj) :=
  stockJoin V (entryBank V T) (V.singleton w)

theorem readBank.ambient (V : ZFCModel.{0}) (T w : V.obj) :
    V.sub (entryBank V T) (readBank V T w) ∧ V.mem w (readBank V T w) :=
  ⟨fun _ i => stockJoin.mem.mpr (.inl i),
    stockJoin.mem.mpr (.inr ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))⟩

theorem check_twice (M : Presentation O) (g : Generic O S) (T : V.obj) :
    check M g (twiceUnion V T) = twiceUnion (extension M g) (check M g T) := by
  unfold twiceUnion
  rw [sharp_ground_union,sharp_ground_union]

theorem check_bank (M : Presentation O) (g : Generic O S) (T : V.obj) :
    check M g (entryBank V T) = entryBank (extension M g) (check M g T) := by
  unfold entryBank
  rw [check_twice,check_twice,check_twice]

def namedThreshold (M : Presentation O) (B γ T a b θ w : V.obj) (s : Nat → V.obj) :=
  (∀ n, sharpLiteralConstructible V B (s n)) ∧
    ∀ {S : Set V.obj} (g : Generic O S),
      g.name ∘ s = thresholdEnv (check M g V.omega) (check M g γ) (check M g T)
        (check M g (twiceUnion V T)) (check M g (twiceUnion V (twiceUnion V T)))
        (check M g (entryBank V T)) (g.name a) (g.name b) (check M g (readBank V T w))
        (check M g θ) (check M g w)

theorem namedThreshold.make (M : Presentation O)
    (pc : sharpLiteralConstructible V B M.carrier)
    (g₀ : sharpLiteralConstructible V B γ) (t₀ : sharpLiteralConstructible V B T)
    (u : sharpLiteralConstructible V B a) (v : sharpLiteralConstructible V B b)
    (o : V.Ordinal θ) (wc : sharpLiteralConstructible V B w) :
    ∃ s, namedThreshold M B γ T a b θ w s := by
  have pair := sharp_marked_pair wc wc
  have twice z (c : sharpLiteralConstructible V B z) :
      sharpLiteralConstructible V B (twiceUnion V z) := sharp_marked_union (sharp_marked_union c)
  have x₁ := twice _ t₀
  have x₂ := twice _ x₁
  have x₃ : sharpLiteralConstructible V B (entryBank V T) := twice _ x₂
  have h : sharpLiteralConstructible V B (readBank V T w) :=
    sharp_marked_union (sharp_marked_pair x₃ pair)
  obtain ⟨n,i,ni⟩ := sharp_marked_labels_total pc (sharp_literal_constructible_all_ordinals V B V.omega_ord)
  obtain ⟨m,j,mj⟩ := sharp_marked_labels_total pc g₀
  obtain ⟨t,k,tk⟩ := sharp_marked_labels_total pc t₀
  obtain ⟨x,l,xl⟩ := sharp_marked_labels_total pc x₁
  obtain ⟨y,r,yr⟩ := sharp_marked_labels_total pc x₂
  obtain ⟨z,d,zd⟩ := sharp_marked_labels_total pc x₃
  obtain ⟨f,e,fe⟩ := sharp_marked_labels_total pc h
  obtain ⟨c,q,cq⟩ := sharp_marked_labels_total pc (sharp_literal_constructible_all_ordinals V B o)
  obtain ⟨p,b₀,pb⟩ := sharp_marked_labels_total pc wc
  refine ⟨thresholdEnv n m t x y z a b f c p,?_,?_⟩
  · exact rowIn.push i (rowIn.push j (rowIn.push k (rowIn.push l (rowIn.push r
      (rowIn.push d (rowIn.push u (rowIn.push v (rowIn.push e (rowIn.push q (fun _ => b₀))))))))))
  intro S g
  rw [check_eq M g ni,check_eq M g mj,check_eq M g tk,check_eq M g xl,check_eq M g yr,
    check_eq M g zd,check_eq M g fe,check_eq M g cq,check_eq M g pb]
  funext a'
  rcases a' with _|_|_|_|_|_|_|_|_|_|a' <;> rfl


end IU13B2.Dyadic.InternalTree.Loom
