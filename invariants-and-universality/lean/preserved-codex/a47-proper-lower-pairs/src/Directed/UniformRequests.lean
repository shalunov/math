import Directed.ConeProfile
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

variable {P₀ : N M → N M → Real M → Prop}
def safe (U : Real M) := fun x => ¬OpenAt U 0 x

theorem finite_subcover (d : ∀ x, safe U x → ∃ e, OpenAt C (cp i e) x) :
    ∃ n, ∀ x, safe U x → ∃ e, e < n ∧ OpenAt C (cp i e) x := by
  let L₀ := fun n x => stage U 0 n x ∨ ∃ e, e < n ∧ stage C (cp i e) n x
  have r : ChoiceDef M L₀ := by
    intro Γ A _ _ n x
    apply (stageD (RV.const U) (Num.const 0) n x).or
    apply D.exN
    let e := Num.norm (V.last A)
    exact (e.lt n.up).and (stageD (RV.const C) ((Num.const i).cp e) n.up x.up)
  have l (n) : Local n (L₀ n) := by
    rintro x y t (v|⟨e,q,w⟩)
    · exact .inl (stageL _ _ _ _ _ t v)
    exact .inr ⟨e,q,stageL _ _ _ _ _ t w⟩
  have u (m n) (p : m ≤ n) (x) : L₀ m x → L₀ n x := by
    rintro (v|⟨e,q,w⟩)
    · exact .inl (stage_mono p x v)
    exact .inr ⟨e,tll q p,stage_mono p x w⟩
  have t (x) : ∃ n, L₀ n x := by
    by_cases b : OpenAt U 0 x
    · obtain ⟨m,v⟩ := (covered _ _ _).mp b
      exact ⟨m,.inl v⟩
    obtain ⟨e,z⟩ := d x b
    obtain ⟨m,y⟩ := (covered _ _ _).mp z
    exact ⟨plus (S e) m,.inr ⟨e,tll (next _) (leP _ _),stage_mono (leQ _ _) _ y⟩⟩
  obtain ⟨n,v⟩ := bounded_stage r l u t
  refine ⟨n,fun x z => ?_⟩
  obtain ⟨e,q,y⟩ := (v x).resolve_left (fun w => z (stage_open _ w))
  exact ⟨e,q,stage_open _ y⟩

theorem closed_bounds (r : Requests M P₀)
    (h : ∀ i, ∃ n, ∀ x, safe U x → ∃ e, e < n ∧ P₀ i e x) :
    ∃ f : Fn M, Inside f ∧ (∀ i, 0 < f i) ∧ ∀ i x, safe U x → ∃ e, e ≤ f i ∧ P₀ i e x := by
  let G₀ := fun i n => ∀ x, safe U x → ∃ e, e < n ∧ P₀ i e x
  have p : SeqDef M G₀ := by
    intro Γ A _ _ i n
    apply allR
    let x := RV.view (V.last A)
    apply (openR U 0 x).neg.imp
    apply D.exN
    let e := Num.norm (V.last A.up)
    exact (e.lt n.up.up).and (r i.up.up e x.up)
  refine ⟨fun i => S (minim (G₀ i)),graph_exists (minD (P:=fun z => G₀ (asN M z))
    (p (Num.norm (V.root M)).up (Num.norm (V.last _)))).s,fun i => ltS.mpr (zle _),?_⟩
  intro i x v
  obtain ⟨e,q,t⟩ := (min_spec (SeqDef.row p i) (h i)).1 x v
  exact ⟨e,ll (le_of_lt q) (le_of_lt (next _)),t⟩

end Observation

end Directed
