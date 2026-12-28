import IU1772ElementaryScripts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Prepends (O U A Y : ZFSet.{u}) :=
  ∀ v ∈ A, v ∈ Y → ∀ x ∈ Y, ∃ w ∈ A, w ∈ Y ∧ Pushes O U v x w

theorem approximate (o : Digits O) (env : Envs N O U A)
    (sub : Y ⊆ U) (p : Prepends O U A Y) (va : v ∈ A) (vy : v ∈ Y)
    (k : Nat) {a : Nat → ZFSet.{u}} (h : Params Y a) :
    ∃ w ∈ A, w ∈ Y ∧ ∃ b, Stores w b ∧ Agree k a b := by
  induction k generalizing a with
  | zero =>
    obtain ⟨b,q⟩ := env.read o va
    exact ⟨v,va,vy,b,q,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨w,wa,wy,b,l,m⟩ := ih (a := fun i => a (i+1)) (fun _ => h _)
    obtain ⟨w',wa',wy',d⟩ := p _ wa wy _ (h 0)
    refine ⟨w',wa',wy',_,push_stores o env wa wa' (sub (h 0)) l d,?_⟩
    intro i g
    cases i with
    | zero => rfl
    | succ i => exact m i (Nat.lt_of_succ_lt_succ g)

theorem elementary (o : Digits O) (env : Envs N O U A)
    (sub : Y ⊆ U) (p : Prepends O U A Y) (va : v ∈ A) (vy : v ∈ Y)
    (cy : C ⊆ Y) (all : ∀ φ, ∃ c ∈ C, Encodes c φ)
    (correct : CorrectChoice U A C F s H)
    (closed : ∀ c ∈ Y, ∀ w ∈ Y, ∀ x ∈ U, pair (pair c w) x ∈ H → x ∈ Y) :
    ElementaryIn Y U := by
  apply tarski sub
  intro φ a l g
  obtain ⟨c,cc,u⟩ := all φ
  obtain ⟨w,wa,wy,b,d,m⟩ := approximate o env sub p va vy (width φ) l
  obtain ⟨r,q⟩ := correct c cc w wa φ u b d
  obtain ⟨x,k,_⟩ := q.mp ((locality U (.ex φ) m).mp g)
  obtain ⟨xu,h,_⟩ := (r x).mp k
  exact ⟨x,closed _ (cy cc) _ wy _ xu k,(locality U φ (m.more x)).mpr h⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
