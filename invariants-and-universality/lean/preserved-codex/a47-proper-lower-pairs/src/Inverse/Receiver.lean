import Inverse.Plan
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {G₀ D₀ H : M.obj} {J : Real M → M.obj} {E O : Real M}

theorem lowerPlan.marginal (p : lowerPlan J Q T P Z) (i : N M) :
    AE (fun R => ready Q T (share P Z i) (join T R)) :=
  p.2.2.mono (fun _ h => h i)

theorem lowerPlan.decode (p : lowerPlan J Q T P Z) (d : i ≠ j)
    (u : family Q T (share P Z i) Y C) (v : family Q T (share P Z j) X E)
    (a : inFiber J B R O Y) (b : inFiber J B W O X) (e : degree (join Y X) = degree O) :
    degree (join C E) = degree O ∧
      ∃ U V, decoder C E = some (U,V) ∧ degree U = degree Y ∧ degree V = degree X := by
  have l := (family_join ((share_join P Z d).trans p.2.1) u v).trans e
  have m := p.1 Y ((join_l _ _).trans ((degree_eq _ _).mp u.2.2).1)
  have n := p.1 X ((join_l _ _).trans ((degree_eq _ _).mp v.2.2).1)
  exact ⟨l,recover_pair m n a b u.1.generic v.1.generic l⟩

/-- Countable coding for an arbitrary preexisting sequence of endpoints. -/
theorem family_rows (ad : AD M)
    (u : ∀ i, ready Q T (share P Z i) (entry M G₀ i)) :
    ∃ D₀, ∀ i, familyRow Q T (share P Z i) (entry M G₀ i) (entry M D₀ i) :=
  real_choice (P:=fun i W => familyRow Q T (share P Z i) (entry M G₀ i) W) ad
    (fun i w => familyRowD Q T (shareD (RV.const P) (RV.const Z) i)
      (entryD (V.const G₀) i) w) (fun i => (u i).row)

/-- The sequence G₀, the order of index pairs, the label and the common
upper are unchanged. This receiver inserts rows only. -/
theorem attach_rows (ad : AD M) (p : lowerPlan J Q T P Z)
    (u : ∀ i, ready Q T (share P Z i) (entry M G₀ i))
    (b : ∀ i, inFiber J B R O (entry M G₀ i))
    (e : ∀ i j, i ≠ j → degree (join (entry M G₀ i) (entry M G₀ j)) = degree O) :
    ∃ D₀, (∀ i, familyRow Q T (share P Z i) (entry M G₀ i) (entry M D₀ i)) ∧
      exactPairs (M:=M) G₀ D₀ ∧
      (∀ i j s t, i ≠ j → degree (join (memberAt (entry M D₀ i) s)
        (memberAt (entry M D₀ j) t)) = degree O) ∧
      ∀ i s t, decoder (memberAt (entry M D₀ i) s) (memberAt (entry M D₀ i) t) = none := by
  obtain ⟨D₀,h⟩ := family_rows ad u
  have a (i j s t) (d : i ≠ j) :=
    p.decode d ((h i).atIndex s) ((h j).atIndex t) (b i) (b j) (e i j d)
  exact ⟨D₀,h,fun i j s t d => (a i j s t d).2,
    fun i j s t d => (a i j s t d).1,fun i s t => (h i).none s t⟩

/-- A common input tape may feed dependent digit projections. The only
measure requirement here is preservation of null sets on each coordinate. -/
def nonsingular (D : Real M → Real M) :=
  ∀ F, Region M F → AE F → AE (fun x => F (D x))

def streamDef (D : N M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {p : Γ → N M} {x : Γ → Real M},
    Num A p → RV A x → RV A (fun z => D (p z) (x z))

theorem lowerPlan.simultaneous (ad : AD M) (p : lowerPlan J Q T P Z)
    {D : N M → Real M → Real M} (u : streamDef D) (h : ∀ i, nonsingular (D i)) :
    AE (fun S => ∀ i, ready Q T (share P Z i) (join T (D i S))) := by
  apply all_fair ad
  · exact fun i x => readyD Q T (shareD (RV.const P) (RV.const Z) i)
      ((RV.const T).join (u i x))
  exact fun i => h i (fun S => ready Q T (share P Z i) (join T S))
    (fun x => readyD Q T (RV.const (share P Z i)) ((RV.const T).join x))
    (p.marginal i)

end Inverse
