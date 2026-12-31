import Directed.Coded
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


def Precision (E : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x y : Γ → Real M},
    Num A i → RV A x → RV A y → D A (fun z => E (i z) (x z) (y z))

variable {E : N M → Real M → Real M → Prop}

theorem Precision.level (h : Precision E) (i) : BiRegion M (E i) :=
  fun x y => h (Num.const _) x y

theorem Precision.upper (h : Precision E) :
    Precision (fun i => upperSet (E i)) := by
  intro Γ A i x y j a b
  apply allR
  let t := RV.view (V.last A)
  exact (D.TLe b.up t).imp (h j.up a.up t)

theorem Precision.cones (h : Precision E) :
    ChoiceDef M (fun i r => 0 < i → OnCone (E i r)) := by
  intro Γ A i x j a
  apply ((Num.const 0).lt j).imp
  apply D.exR
  exact h.upper j.up a.up (RV.view (V.last _))

theorem precision_intersection (ad : AD M) (h : Precision E)
    (u : ∀ j, 0 < j → OnCone (E j R)) :
    OnCone (fun T => ∀ j, 0 < j → E j R T) := by
  let P₀ := fun j t => 0 < j → upperSet (E j) R t
  have d : ChoiceDef M P₀ :=
    fun j t => ((Num.const 0).lt j).imp (h.upper j (RV.const R) t)
  have e (j) : ∃ t, P₀ j t := by
    by_cases l : 0 < j
    · obtain ⟨t,b⟩ := u j l
      exact ⟨t,fun _ => b⟩
    exact ⟨R,fun v => (l v).elim⟩
  obtain ⟨G₀,p⟩ := real_choice ad d e
  exact ⟨bankTape M G₀,fun T v j w => p j w T ((bank_le G₀ j).trans v)⟩

/-- The initial exceptional set may depend on j. The result chooses a
single k before the root and the upper, then covers every precision. -/
theorem uniform_precision (ad : AD M) (h : Precision E)
    (v : ∀ j, degreeClosed (E j))
    (w : ∀ j, 0 < j → AE (fun R => ∀ b, ∃ T, TLe b T ∧ E j R T)) (P : Real M) :
    ∃ k, AE (fun R => ∀ T, TLe (join k (join P R)) T → ∀ j, 0 < j → E j R T) := by
  have a (j) : AE (fun R => 0 < j → OnCone (E j R)) := by
    by_cases l : 0 < j
    · exact (w j l).mono fun r c _ =>
        cone_of_cofinal ad _ (fun t => h.level j (RV.const r) t) (v j r) c
    exact certain fun _ g => (l g).elim
  have b := (all_fair ad h.cones a).mono (fun _ p => precision_intersection ad h p)
  have f : BiRegion M (fun r t => ∀ j, 0 < j → E j r t) := by
    intro Γ A x y u q
    apply D.allN
    let k := Num.norm (V.last A)
    exact ((Num.const 0).lt k).imp (h k u.up q.up)
  obtain ⟨k,e⟩ := fairBound ad f b
  exact ⟨k,e.mono fun _ c _ p =>
    c _ ((join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))).trans p)⟩

end Directed
