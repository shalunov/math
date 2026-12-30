import B2RankReads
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

def visibleAt (V : ZFCModel.{0}) (K n a i : V.obj) :=
  ∃ m u, V.mem m n ∧ takeBits V a m u ∧ rowStamp V K i m u

def matchWindow (V : ZFCModel.{0}) (π i n x a : V.obj) :=
  ∀ j k, V.mem j n → V.mem k n → Address V π i j k → (V.mem j x ↔ V.mem k a)

def rankWindow (V : ZFCModel.{0}) (J K n a F : V.obj) :=
  ∀ i j u v, V.mem i n → V.mem j n → visibleAt V K n a i → visibleAt V K n a j →
    V.atPair J i j → V.atPair F i u → V.atPair F j v → V.mem v u

def atLevelOn (V : ZFCModel.{0}) (ω o l π γ κ K J A D n x y w : V.obj) :=
  V.mem n ω ∧ V.sub x n ∧ V.sub y n ∧ V.Map w n γ ∧
    ∃ a f, V.sub a n ∧ V.Map f n κ ∧ readLetters V A D w a f ∧
      matchWindow V π o n x a ∧ matchWindow V π l n y a ∧ rankWindow V J K n a f

abbrev atLevel (V : ZFCModel.{0}) := atLevelOn V V.omega V.empty V.one

def rankTree (V : ZFCModel.{0}) (π γ κ K J A D T : V.obj) :=
  ∀ z, V.mem z T ↔ ∃ n x y w, z = taggedWord V n x y w ∧ atLevel V π γ κ K J A D n x y w

theorem rankTree.entry (t : rankTree V π γ κ K J A D T) :
    V.mem (taggedWord V n x y W) T ↔ atLevel V π γ κ K J A D n x y W := by
  refine ⟨fun h => ?_,fun h => (t _).mpr ⟨_,_,_,_,rfl,h⟩⟩
  obtain ⟨_,_,_,_,r,a⟩ := (t _).mp h
  obtain ⟨rfl,u⟩ := ordered_inj (M := V) r
  obtain ⟨rfl,v⟩ := ordered_inj (M := V) u
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact a

theorem takeBits.asSub (t : takeBits V x n a) : V.sub a n := fun _ h => ((t _).mp h).1

theorem takeBits.within (t : takeBits V x n a) (m : V.mem i n) : V.mem i a ↔ V.mem i x :=
  (t _).trans ⟨And.right,fun h => ⟨m,h⟩⟩

theorem takeBits.lower (t : takeBits V x n a) (s : V.sub m n) :
    takeBits V a m b ↔ takeBits V x m b := by
  have h (i : V.obj) : (V.mem i m ∧ V.mem i a) ↔ (V.mem i m ∧ V.mem i x) :=
    ⟨fun ⟨r,z⟩ => ⟨r,(t.within (s _ r)).mp z⟩,fun ⟨r,z⟩ => ⟨r,(t.within (s _ r)).mpr z⟩⟩
  exact ⟨fun d i => (d i).trans (h i),fun d i => (d i).trans (h i).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
