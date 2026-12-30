import FirstJump.Internal.Shifted.Projection
import FirstJump.Minima.Internal.Random
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Computes RR.Internal.Listing.Lottery.Shift
variable {B X Y r m : Real M} {d : N M} {a b c e : Fn M} {C : Real M → Prop}

theorem random_adjoin (h : MartinLof B m) :
    AE (fun t => MartinLof (join B t) m) := by
  obtain ⟨E,_,a,p⟩ := Minima.Internal.ae_random h
  intro k
  obtain ⟨U,c,v⟩ := a k
  exact (cheaper (cap_thin c) (.inr (next _))).sub
    fun t g => v t (not_not.mp fun q => g (p t q))

theorem random_down (e : TLe X Y) (h : MartinLof Y m) : MartinLof X m :=
  fun _ _ v => h _ _ (Computes.trans e v)

abbrev RandomMinimum (Y m : Real M) := Minima.Internal.RandomMinimum Y m

theorem minimum_iff : RandomMinimum Y m ↔ MartinLof Y m ∧
    ∃ U, TLe U Y ∧ Minimum (fun r => ¬OpenAt U 0 r) m := by
  constructor
  · intro h
    obtain ⟨U,c,_,v,t⟩ := Minima.Internal.RandomMinimum.present h
    exact ⟨h.1,U,c,v,t⟩
  rintro ⟨h,U,c,v,t⟩
  exact ⟨h,_,⟨U,c,fun _ => Iff.rfl⟩,v,t⟩

/-- The same lexicographic minimum works at every good presentation
of a fixed name class outside a null set independent of the presentation.
No particular witnessing name is given to any projection machine. -/
theorem simultaneous (u : TLe B X) (d : ClosedCode X C) (h : ∃ c, C c) :
    ∃ m, Minimum (K B C) m ∧
      AE (fun t => ∀ Y, TLe B Y → ClosedCode Y C →
        (∀ c, C c → TLe Y (join (join B c) t)) → RandomMinimum Y m) := by
  obtain ⟨m,k,⟨c,w,p⟩,l⟩ := common_minimum u d h
  exact ⟨m,k,(random_adjoin p).mono fun _ v Y g a e =>
    minimum_iff.mpr ⟨random_down (e c w) v,l Y g a⟩⟩

end FirstJump.Internal.Shifted
