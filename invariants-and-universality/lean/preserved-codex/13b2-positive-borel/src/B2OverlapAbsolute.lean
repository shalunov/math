import B2OverlapFixed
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

theorem pinnedTree.read (q : pinnedTree V T x y U) (p : ordinalProjection V γ U a b)
    (s : V.mem x (C V)) (t : V.mem y (C V)) (u : V.mem a (C V)) (v : V.mem b (C V)) :
    a = x ∧ b = y ∧ ordinalProjection V γ T a b := by
  obtain ⟨f,m,r⟩ := p
  have part (n) (i : V.mem n V.omega) :
      ∃ w c d, V.Map w n γ ∧ V.sub w f ∧ takeBits V a n c ∧ takeBits V b n d ∧
        takeBits V x n c ∧ takeBits V y n d ∧ V.mem (taggedWord V n c d w) T := by
    obtain ⟨w,z,k,c,d,_,_,_,h,l,rfl,rfl,rfl,g⟩ := r _ i
    obtain ⟨j,n',c',d',_,e,h',l'⟩ := (q _).mp g
    obtain ⟨rfl,e₁⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,e₂⟩ := ordered_inj (M := V) e₁
    obtain ⟨rfl,_⟩ := ordered_inj (M := V) e₂
    exact ⟨_,_,_,z,k,h,l,h',l',j⟩
  have test (n) (i : V.mem n V.omega) :
      (V.mem n a ↔ V.mem n x) ∧ (V.mem n b ↔ V.mem n y) := by
    obtain ⟨_,_,_,_,_,h,l,h',l',_⟩ := part _ (V.laws.infinity.1.2 _ i)
    have d : V.mem n (V.succ n) := (V.mem_succ _ _).mpr (.inr rfl)
    exact ⟨by simpa only [and_iff_right d] using (h n).symm.trans (h' n),
      by simpa only [and_iff_right d] using (l n).symm.trans (l' n)⟩
  have sub {x} (p : V.mem x (C V)) := (V.laws.power_spec _ _).mp p
  refine ⟨V.laws.ext _ _ (fun n => ⟨fun i => (test _ (sub u _ i)).1.mp i,
    fun i => (test _ (sub s _ i)).1.mpr i⟩),
    V.laws.ext _ _ (fun n => ⟨fun i => (test _ (sub v _ i)).2.mp i,
    fun i => (test _ (sub t _ i)).2.mpr i⟩),f,m,?_⟩
  intro n i
  obtain ⟨_,_,_,z,k,h,l,_,_,j⟩ := part _ i
  exact ⟨_,z,k,_,_,_,_,_,h,l,rfl,rfl,rfl,j⟩

theorem ordinalProjection.absolute (ι : Inclusion V N₀) (s : V.mem x (C V))
    (t : V.mem y (C V)) :
    ordinalProjection N₀ (ι.j γ) (ι.j T) (ι.j x) (ι.j y) ↔ ordinalProjection V γ T x y := by
  refine ⟨?_,ordinalProjection.up ι⟩
  intro p
  obtain ⟨U,h⟩ := pin_sections V T x y
  have u := h.retains ι p
  obtain ⟨_,_,d⟩ := overlapGraph.build V γ U U
  obtain ⟨_,r⟩ := d.restore ι u u
  obtain ⟨_,_,j,k,a,_⟩ := r.realize d
  obtain ⟨rfl,rfl,v⟩ := h.read a s t j k
  exact v

end IU13B2.Dyadic.InternalTree.Loom
