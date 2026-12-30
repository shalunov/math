import B2RankCases
import RelaySharedCopyReceiversNative
import IU13BNativeClosedSectionTree
import IU13BNativeBorelClosedProjection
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

def rawRow (V : ZFCModel.{0}) (π t i a : V.obj) :=
  ∀ n, V.mem n a ↔ Bit V π t i n

def rawInputs (V : ZFCModel.{0}) (π x y t : V.obj) :=
  rawRow V π t V.empty x ∧ rawRow V π t V.one y

def inRawTrack (V : ZFCModel.{0}) (π i k : V.obj) :=
  ∃ j, Address V π i j k

theorem rawRow.same (h : rawRow V π t₀ i x) (k : rawRow V π t₀ i y) : x = y :=
  V.laws.ext _ _ (fun n => (h n).trans (k n).symm)

theorem bit_at_address (d : Grid V π) (e : Address V π i n k) :
    Bit V π t₀ i n ↔ V.mem k t₀ := by
  refine ⟨?_,fun u => ⟨_,u,e⟩⟩
  rintro ⟨l,m,a⟩
  have s := d.choose_spec.2.1
  exact ((map_at s (address_iff.mp a)).symm.trans (map_at s (address_iff.mp e))) ▸ m

theorem rawRow.read (p : rawRow V π t₀ i a) (d : Grid V π) (e : Address V π i n k) :
    V.mem n a ↔ V.mem k t₀ := (p _).trans (bit_at_address d e)

def avoidRow (V : ZFCModel.{0}) (π i t₁ t₂ : V.obj) :=
  ∀ k, ¬inRawTrack V π i k → (V.mem k t₁ ↔ V.mem k t₂)

theorem avoidRow.other (h : avoidRow V π i t₁ t₂) (d : Grid V π) (l : j ≠ i)
    (a : rawRow V π t₁ j x) : rawRow V π t₂ j x := by
  intro n
  rw [a n]
  exact exists_congr fun k => and_congr_left fun p =>
    h _ (fun ⟨_,v⟩ => l (d.unique p v).1)

theorem raw_write (d : Grid V π) (w : V.mem i V.omega) (h : V.mem x (C V))
    (b : V.mem t₀ (C V)) :
    ∃ y, V.mem y (C V) ∧ rawRow V π y i x ∧ avoidRow V π i t₀ y := by
  obtain ⟨y,c⟩ := V.cut V.omega (push π (push i (push x (V.env t₀))))
    (fun s => (∃ n, V.mem n (s 3) ∧ Address V (s 1) (s 2) n (s 0)) ∨
      (¬inRawTrack V (s 1) (s 2) (s 0) ∧ V.mem (s 0) (s 4)))
    (by unfold inRawTrack Address; sets16410)
  change ∀ k, V.mem k y ↔ V.mem k V.omega ∧ ((∃ n, V.mem n x ∧ Address V π i n k) ∨
    (¬inRawTrack V π i k ∧ V.mem k t₀)) at c
  refine ⟨y,(V.laws.power_spec _ _).mpr fun _ u => ((c _).mp u).1,?_,?_⟩
  · intro n
    constructor
    · intro m
      obtain ⟨k,r,s⟩ := d.total w ((V.laws.power_spec _ _).mp h _ m)
      exact ⟨_,(c _).mpr ⟨r,.inl ⟨_,m,s⟩⟩,s⟩
    rintro ⟨k,l,p⟩
    rcases ((c _).mp l).2 with ⟨_,u,v⟩|⟨r,_⟩
    · exact (d.unique v p).2 ▸ u
    exact (r ⟨_,p⟩).elim
  intro k r
  refine ⟨fun e => (c _).mpr ⟨(V.laws.power_spec _ _).mp b _ e,.inr ⟨r,e⟩⟩,?_⟩
  intro e
  exact (((c _).mp e).2.resolve_left (fun ⟨_,_,p⟩ => r ⟨_,p⟩)).2

end IU13B2.Dyadic.InternalTree.Loom
