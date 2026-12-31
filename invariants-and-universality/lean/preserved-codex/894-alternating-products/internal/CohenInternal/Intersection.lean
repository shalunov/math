import CohenInternal.Countable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

variable {Y : N M → M.obj → Prop}

def simultaneous (W : Real M) (n : N M) (Y : N M → M.obj → Prop) (i : N M) :=
  pick M.empty (fun U => ∀ T, M.mem T U ↔
    M.mem T (Nodes M) ∧ ∀ j, Allowed W n Y j i T)

theorem simultaneousD (W : Real M) (n : N M) (d : Family M Y) (i : Num C I) :
    V C (fun z => simultaneous W n Y (I z)) := by
  apply V.pick (V.const _)
  apply D.all
  let t := V.last C.up
  apply D.iff (t.mem (V.last C).up)
  apply D.and (t.mem (V.const _))
  apply D.allN
  exact allowedD W n d (Num.norm (V.last C.up.up)) i.up.up.up t.up

theorem simultaneous_iff (W : Real M) (n : N M) (d : Family M Y) (i : N M) (T : M.obj) :
    M.mem T (simultaneous W n Y i) ↔ M.mem T (Nodes M) ∧ ∀ j, Allowed W n Y j i T := by
  obtain ⟨U,t⟩ := sep (Nodes M) (p:=fun K => ∀ j, Allowed W n Y j i K)
    (D.allN (allowedD W n d (Num.norm (V.last _)) (Num.const _) (V.root M).up))
  have e : simultaneous W n Y i = U :=
    pick_spec t fun _ g => M.ext _ _ fun u => (g u).trans (t u).symm
  rw [e,t]

/-- Fullness is closed under every model-definable countable intersection.
No induction on external length or interchange of the letters is used. -/
theorem Full.countable (ad : AD M) (d : Family M Y) (v : ∀ j, Full W n (Y j)) :
    Full W n (fun T => ∀ j, Y j T) := by
  obtain ⟨K,s⟩ := seq_exists M (f:=simultaneous W n Y)
    (simultaneousD W n d (Num.norm (V.root M)))
  have k (i : N M) (T : M.obj) : M.mem T (cut K i) ↔
      M.mem T (Nodes M) ∧ ∀ j, Allowed W n Y j i T := by
    rw [cut,s,simultaneous_iff W n d]
  refine ⟨K,(k _ _).mpr ⟨(M.power_spec _ _).mpr (fun _ h => (M.empty_spec _ h).elim),?_⟩,?_,?_⟩
  · intro j
    exact v j
  · intro i l T h
    have q : ChoiceDef M (fun j r => Allowed W n Y j (S i) (push T i r)) :=
      fun j r => allowedD W n d j (Num.const _) (pushD (V.const _) (Num.const _) r)
    have b := Draw.countable ad q (fun j => (((k _ _).mp h).2 j).children l)
    exact b.mono fun r t => (k _ _).mpr ⟨push_bound _ _ _,t⟩
  intro T h j
  obtain ⟨_,u,_,z⟩ := ((k _ _).mp h).2 j
  exact z _ u

theorem not_full_some (ad : AD M) (d : Family M Y)
    (v : ¬Full W n (fun T => ∀ j, Y j T)) : ∃ j, ¬Full W n (Y j) :=
  not_forall.mp (mt (Full.countable ad d) v)

end CohenWords.Internal
