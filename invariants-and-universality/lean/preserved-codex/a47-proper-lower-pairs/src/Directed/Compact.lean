import Directed.Uniform
import FirstJump.Internal.Estimates.Resolution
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

def DrawD (L : Real M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → FnV A (fun z => L (x z))

theorem DrawD.inside (d : DrawD L) (X : Real M) : Inside (L X) :=
  graph_exists ((d (RV.const X)).call (Num.norm (V.root M)))

/-- Remove a small open set from the original draw. All coordinates
of its graph are then relatively open there, at once. -/
theorem visible (ad : AD M) (d : DrawD L) (k : N M) :
    ∃ U C, Thin (OpenAt U 0) k ∧ ∀ X, ¬OpenAt U 0 X → ∀ i v,
      L X i ≠ v ↔ OpenAt C (cp i v) X := by
  let W := fun j X => L X (lo j) ≠ hi j
  have t : ChoiceDef M W := fun j x => (((d x).call j.lo).eq j.hi).neg
  obtain ⟨U,C,a,b⟩ := open_rows ad t k
  refine ⟨U,C,a,fun X e i v => ?_⟩
  simpa only [W,lo_cp,hi_cp] using b X e (cp i v)

def missing (L : Real M → Fn M) (U V : Real M) (k w : N M) :=
  ∀ X, IU823FO.tab k (L X) = w → OpenAt U 0 X ∨ OpenAt V 0 X

theorem missingD (d : DrawD L) (U V : Real M) (i : Num A p) (j : Num A q) :
    D A (fun a => missing L U V (p a) (q a)) := by
  apply D.allR
  let x := RV.view (IU823FO.V.last A)
  exact ((i.up.tab (d x)).eq j.up).imp
    ((openD (RV.const U) (Num.const 0) x).or (openD (RV.const V) (Num.const 0) x))

theorem missing_mono (d : DrawD L) (a : Inside x₀) (l : i ≤ j)
    (e : missing L U V i (IU823FO.tab i x₀)) : missing L U V j (IU823FO.tab j x₀) := by
  intro X q
  apply e X
  apply tab_same (d.inside _) a
  intro k t
  have w := tll t l
  exact (look_tab (d.inside _) w).symm.trans
    ((congrArg (fun s => IU823FO.look s k) q).trans (look_tab a w))

/-- Compactness is applied on the original coin tape. No continuity of the
transformed draw and no definability of the good event F is assumed. -/
theorem compact_image {F : Fn M → Prop} (d : DrawD L) (a : Inside x₀)
    (u : ∀ X, ¬OpenAt U 0 X → ∀ i v, L X i ≠ v ↔ OpenAt C (cp i v) X)
    (v : ∀ X, ¬F (L X) → OpenAt V 0 X) (h : ¬F x₀) :
    ∃ n, missing L U V n (IU823FO.tab n x₀) := by
  let E := fun n X => stage U 0 n X ∨ stage V 0 n X ∨
    ∃ i, i < n ∧ stage C (cp i (x₀ i)) n X
  have e : ChoiceDef M E := by
    intro Γ A I X n x
    apply D.or (stageD (RV.const _) (Num.const _) n x)
    apply D.or (stageD (RV.const _) (Num.const _) n x)
    apply D.exN
    let i := Num.norm (IU823FO.V.last A)
    exact (i.lt n.up).and (stageD (RV.const _) (i.cp ((FnV.fixed a).call i)) n.up x.up)
  have l (n) : Local n (E n) := by
    rintro x y q (p|p|⟨i,t,p⟩)
    · exact .inl (stageL _ _ _ _ _ q p)
    · exact .inr (.inl (stageL _ _ _ _ _ q p))
    exact .inr (.inr ⟨i,t,stageL _ _ _ _ _ q p⟩)
  have z (m n) (g : m ≤ n) (x) : E m x → E n x := by
    rintro (p|p|⟨i,t,p⟩)
    · exact .inl (stage_mono g _ p)
    · exact .inr (.inl (stage_mono g _ p))
    exact .inr (.inr ⟨i,tll t g,stage_mono g _ p⟩)
  have w (x) : ∃ n, E n x := by
    by_cases b : OpenAt U 0 x
    · obtain ⟨n,t⟩ := (covered _ _ _).mp b
      exact ⟨n,.inl t⟩
    by_cases p : F (L x)
    · obtain ⟨i,r⟩ : ∃ i, L x i ≠ x₀ i := by
        apply Classical.byContradiction
        intro y
        have r : L x = x₀ := funext fun i => not_not.mp fun t => y ⟨i,t⟩
        exact h (r ▸ p)
      obtain ⟨m,t⟩ := (covered _ _ _).mp ((u x b _ _).mp r)
      exact ⟨plus (S i) m,.inr (.inr ⟨i,tll (next _) (leP _ _),stage_mono (leQ _ _) _ t⟩)⟩
    obtain ⟨n,t⟩ := (covered _ _ _).mp (v _ p)
    exact ⟨n,.inr (.inl t)⟩
  obtain ⟨n,r⟩ := bounded_stage e l z w
  refine ⟨n,fun x q => ?_⟩
  by_cases b : OpenAt U 0 x
  · exact .inl b
  rcases (r x).resolve_left (fun t => b (stage_open _ t)) with t|⟨i,s,t⟩
  · exact .inr (stage_open _ t)
  have j : L x i = x₀ i := (look_tab (d.inside x) s).symm.trans
    ((congrArg (fun v => IU823FO.look v i) q).trans (look_tab a s))
  exact ((u x b i _).mpr (stage_open _ t) j).elim

end Product

end Directed
