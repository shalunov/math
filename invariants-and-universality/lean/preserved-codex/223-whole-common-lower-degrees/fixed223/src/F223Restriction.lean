import F223Actual
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding

variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

theorem valD {r : Γ → Real M} (Y : M.obj) (x : Real M) (a : RV A r) :
    V A (fun t => Project.value Y x (r t)) :=
  (V.const Y).rd (V.degree ((RV.const x).join a))

theorem output_listsD (Y : M.obj) (x : Real M) (d : Region M P) :
    Region M (fun r => P r → escapesLists (equalOutput Y x P r)) := by
  intro Γ A r a
  apply (d a).imp
  apply D.all; apply D.exR
  let s := RV.view (V.last A.up)
  apply ((d s).and ((valD Y x s).eq (valD Y x a.up.up))).and
  apply D.allN
  let i := Num.norm (V.last A.up.up)
  exact (sameD s.up (RV.view ((V.last A).up.up.rd i.v))).neg

theorem right_halves (B : M.obj) :
    ∃ D, ∀ j : N M, ∀ s t, IU222FO.row M B j.v = join s t → IU222FO.row M D j.v = t := by
  let F := fun i => halve (IU222FO.row M B i) (Slice.right M)
  have d : RV (base M) F := by
    unfold F halve
    apply FnV.tape
    let j := Num.norm (V.last (base M))
    have a := RV.view ((V.const B).rd (V.root M))
    have z : Num (base M).up (fun t => Slice.index (Slice.right M) (asN M t.2)) := by
      simp only [Slice.index,ite_eq_right (neq M)]
      exact (j.add j).s
    exact bitD a.up z
  refine ⟨rowsOf M M.omega F,fun j s t e => ?_⟩
  rw [row_rowsOf d j.ok]
  unfold F
  rw [e]
  apply Real.by_bit
  intro i
  rw [halve_bit,Slice.index,ite_eq_right (neq M)]
  exact (join_spec _ _ _).2

theorem unlisted_join (Y : M.obj) (x y : Real M) (P : Real M → Prop) (r : Real M)
    (t : escapesLists (equalOutput Y (join x y) (fun u => P (join y u)) r)) :
    escapesLists (equalOutput Y x P (join y r)) := by
  intro B
  obtain ⟨D,q⟩ := right_halves B
  obtain ⟨s,⟨v,u⟩,g⟩ := t D
  refine ⟨join y s,⟨v,?_⟩,fun j e => g j (q j _ _ e.symm).symm⟩
  rw [Project.value,Project.value,Slice.assoc,Slice.assoc x y r]
  exact u

/-- Either the observed degree computes the entire joined input
almost surely, or on every definable restriction almost all fibers
escape *each* internal enumeration. No family of lists is chosen. -/
theorem input_dichotomy (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x) :
    recovers Y x ∨ wide Y x := by
  apply or_iff_not_imp_left.mpr
  intro h P p
  have v : RV (base M) (Slice.merge M) := by unfold Slice.merge IU222FO.row; cp223
  apply (join_law ad _ (output_listsD Y x p v)).mpr
  apply ((diffuse_extensions ad f d).both (uncharged_extensions ad h)).imp
  intro y u
  apply (unlisted_output ad f u.1 u.2 (fun r => P (join y r))
    (fun r => p ((RV.const _).join r))).imp
  exact fun r k t => unlisted_join Y x y P r (k t)

def listable (Y : M.obj) (x : Real M) (P : Real M → Prop) :=
  ∀ r, P r → ∃ B : M.obj, ∀ s, equalOutput Y x P r s → ∃ j : N M, s = IU222FO.row M B j.v

def light (Y : M.obj) (x : Real M) :=
  ∃ P, Region M P ∧ ¬AE M (fun r => ¬P r) ∧ listable Y x P

theorem listable_recovers (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x)
    (u : light Y x) : recovers Y x := by
  obtain ⟨P,p,k,t⟩ := u
  apply (input_dichotomy ad f d).resolve_right
  intro w
  apply k
  apply (w P p).imp
  intro r e h
  obtain ⟨B,c⟩ := t r h
  obtain ⟨s,b,a⟩ := e h B
  obtain ⟨i,l⟩ := c s b
  exact a i l

end IU223FO.Fixed
