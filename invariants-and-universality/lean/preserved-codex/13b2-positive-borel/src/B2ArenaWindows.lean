import B2LevelClosure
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

theorem sameSlice (h : MatchesWord V x y n) : takeBits V x n a ↔ takeBits V y n a := by
  have e (i) : V.mem i n ∧ V.mem i x ↔ V.mem i n ∧ V.mem i y :=
    and_congr_right (fun j => h i j)
  exact ⟨fun p i => (p _).trans (e i),fun p i => (p _).trans (e i).symm⟩

theorem sameWindow (T : V.obj) (w : V.mem n V.omega)
    (s : MatchesWord V x a n) (t : MatchesWord V y b n) :
    V.app (sectionLevels V T x y) n = V.app (sectionLevels V T a b) n := by
  apply V.laws.ext
  intro u
  rw [(sectionLevels.read V T x y).2 _ w,(sectionLevels.read V T a b).2 _ w]
  unfold sectionEntry
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr (sameSlice s)
      (and_congr (sameSlice t) Iff.rfl)

theorem dropped.window (t : dropped V d) (w : V.mem n V.omega) (hx : real V x) (ha : real V a)
    (u : MatchesWord V x a (V.succ n)) : MatchesWord V (V.app d x) (V.app d a) n := by
  intro i m
  have j := V.omega_ord.1 _ w _ m
  have r : V.mem (V.succ i) (V.succ n) := by
    apply (V.mem_succ _ _).mpr
    rcases V.omega_ord.2.2 _ _ (V.laws.infinity.1.2 _ j) w with e|e|e
    · exact .inr e
    · exact .inl e
    rcases (V.mem_succ _ _).mp e with h|h
    · exact (InternalTree.not_self (V.omega_ord.2.1 _ w _ m _ h)).elim
    subst i
    exact (InternalTree.not_self m).elim
  exact (t.2 _ hx i j).trans ((u _ r).trans (t.2 _ ha i j).symm)

theorem dropped.section (t : dropped V d) (T : V.obj) (w : V.mem n V.omega)
    (hx : real V x) (ha : real V a) (u : MatchesWord V x a (V.succ n))
    (v : MatchesWord V y b n) :
    V.app (sectionLevels V T y (V.app d x)) n = V.app (sectionLevels V T b (V.app d a)) n :=
  sameWindow T w v (t.window w hx ha u)

end IU13B2.Dyadic.InternalTree.Loom
