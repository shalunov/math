import B2CompressOmega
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

def relationRank (V : ZFCModel.{0}) (π x f : V.obj) :=
  ∀ i j, V.mem i V.omega → V.mem j V.omega → Bit V π x i j →
    V.mem (V.app f j) (V.app f i)

def relationStream (V : ZFCModel.{0}) (π x f : V.obj) :=
  V.Map f V.omega V.omega ∧
    ∀ i, V.mem i V.omega → Bit V π x (V.app f i) (V.app f (V.succ i))

theorem relation_certificates (V : ZFCModel.{0}) (π x : V.obj) :
    (relationWF V V.omega π x → ∃ f, V.Map f V.omega V.omegaOne ∧ relationRank V π x f) ∧
    (¬relationWF V V.omega π x → ∃ f, relationStream V π x f) := by
  obtain ⟨R,r⟩ := V.relate V.omega V.omega (push π (V.env x))
    (fun s => Bit V (s 2) (s 3) (s 1) (s 0)) (by unfold Bit Address; sets16410)
  change V.Rel V.omega V.omega R (fun i j => Bit V π x j i) at r
  constructor
  · intro w
    have c : ¬∃ f, V.Map f V.omega V.omega ∧ ∀ i, V.mem i V.omega →
        V.atPair R (V.app f (V.succ i)) (V.app f i) := by
      rintro ⟨f,m,b⟩
      exact w.no_stream m fun i h =>
        (r.2 _ _ (m.2 _ (V.laws.infinity.1.2 _ h)).1 (m.2 _ h).1).mp (b _ h)
    obtain ⟨γ,f,o,m,q⟩ := ranked_attempt_tree c
    obtain ⟨g,l,h⟩ := compress_omega_rank o m
    exact ⟨g,l,fun i j a b p => h _ _ b a (q _ _ b a ((r.2 _ _ b a).mpr p))⟩
  intro z
  have n : ¬InternallyWellFounded V V.omega R := by
    intro w
    apply z
    intro B s c
    obtain ⟨i,k,q⟩ := w B s c
    exact ⟨i,k,fun j u v => q j u ((r.2 _ _ (s _ u) (s _ k)).mpr v)⟩
  obtain ⟨B,f,s,m,t⟩ := internal_descending_sequence n
  have p (i) (h : V.mem i V.omega) := s _ (m.2 i h).1
  exact ⟨f,⟨m.1,fun i h => ⟨p _ h,(m.2 _ h).2⟩⟩,fun i h =>
    (r.2 _ _ (p _ (V.laws.infinity.1.2 _ h)) (p _ h)).mp (t _ h)⟩

theorem relationRank.sound (m : V.Map f V.omega κ) (h : relationRank V π x f) :
    relationWF V V.omega π x := by
  intro S s l
  obtain ⟨Y,y⟩ := V.cut κ (push S (V.env f))
    (fun t => ∃ i, V.mem i (t 1) ∧ V.atPair (t 2) i (t 0)) (by sets16410)
  have u (i) (p : V.mem i S) := (y _).mpr ⟨(m.2 _ (s _ p)).1,i,p,(m.2 _ (s _ p)).2⟩
  obtain ⟨i,k⟩ := l
  obtain ⟨v,b,w⟩ := V.laws.foundation Y (fun e => V.laws.empty_spec _ (e ▸ u i k))
  obtain ⟨_,j,r,q⟩ := (y _).mp b
  change V.atPair f j v at q
  rw [← map_at m q] at w
  exact ⟨j,r,fun n t p => w _ (h _ _ (s _ r) (s _ t) p) (u n t)⟩

end IU13B2.Dyadic.InternalTree.Loom
