import CohenInternal.Atom
import RR.ModelOvertCut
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

open Reading Listing.Lottery Listing.Lottery.Shift

open IU823FO.Machine (Smallest)

def Follows (p : Op M) (B Z : Real M) (k : N M) (R : Real M) :=
  ∃ d, Writes p B R d (Cyl Z k)

theorem Follows.shorten (f : Follows p B Z k R) (l : i ≤ k) :
    Follows p B Z i R := by
  obtain ⟨d,y⟩ := f
  refine ⟨d,fun j u => ?_⟩
  rw [Cyl,lo_tab] at u
  obtain ⟨z,v,t,e⟩ := y j (by rw [Cyl,lo_tab];exact tll u l)
  rw [Cyl,look_tab (bitIn Z) (tll u l)] at e
  rw [Cyl,look_tab (bitIn Z) u]
  exact ⟨z,v,t,e⟩

theorem prefix_decay (ad : AD M) (den : Density M) (p : Op M) (a : ¬TLe Z B) (b : N M) :
    ∃ k, ∀ i, k ≤ i → Thin (Follows p B Z i) b := by
  let P := fun i r => Correct p B Z r ∨ ¬Follows p B Z i r
  have d : ChoiceDef M P := by
    intro Γ C J X i x
    apply D.or (correctD p (RV.const _) (RV.const _) x)
    apply D.neg;apply D.exN
    exact writesD p (RV.const B) x.up (Num.norm (V.last C)) (cylD (RV.const Z) i.up)
  have u : nested P := fun l _ h => Or.imp id (fun t w => t (Follows.shorten w l)) h
  have c (x) : ∃ i, P i x := by
    by_cases v : Correct p B Z x
    · exact ⟨0,.inl v⟩
    obtain ⟨i,t⟩ := not_forall.mp v
    exact ⟨i,.inr t⟩
  obtain ⟨k,h⟩ := eventual_all ad d u c (S b)
  refine ⟨k,fun i l => (h.either (atom_thin p den a (S b))).sub ?_⟩
  intro r t
  by_cases v : Correct p B Z r
  · exact .inr v
  exact .inl fun q => (q.resolve_left v) (t.shorten l)

theorem singleton_cheap {u t : N M}
    (m : ∀ w, Mask (hi t) w ↔ w = Cyl Z k)
    (v : Thin (Follows p B Z k) (S (plus (S j) (S u)))) (d : N M) :
    Cheap p j t u (Cyl B d) d := by
  obtain ⟨U,b,g⟩ := v
  have y := clopen_le (byTimeR p t B d) (byTimeL p t B d) b (by
    rintro r ⟨w,_,_,a,h⟩
    rw [(m w).mp a] at h
    exact g _ ⟨d,h⟩)
  rw [byTime_size,stretch_s] at y
  apply (split_lt _ _).resolve_right
  intro e
  let s := stretch (count (ByWord p t (Cyl B d) d)) (plus (S j) (S u))
  have x := strictR s (tll (pow_pos d) e)
  rw [p0] at x
  exact nlt e (tll x y)

end CohenWords.Internal
