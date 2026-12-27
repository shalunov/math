import F223Escape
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
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

/-- A collision in every prescribed cylinder, witnessed inside the
restriction. The reduction is allowed both the fixed base and a parameter. -/
theorem close_escape (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : ¬Eventual G 1)
    (z : Real M) (d : Region M P) :
    AE M (fun r => P r → ∀ n, ∃ s, P s ∧ Agree r s n ∧ Root G r = Root G s ∧
      ¬TLe r (join (join x z) s) ∧ degree (join x r) ≠ degree (join x s)) := by
  let v := join x z
  let A := fun w r => P r ∧ InCyl r w
  let T := fun w r => A w r ∧ ¬Escape G v (A w) r
  have c : ChoiceDef M T := by
    intro Γ B i r b a
    apply D.and ((d a).and (inCylD a b))
    apply D.neg; apply D.exR
    let s := RV.view (V.last B)
    exact ((d s).and (inCylD s b.up)).and ((sameD (rootD G a.up) (rootD G s)).and
      (D.TLe a.up ((RV.const v).join s)).neg)
  have k (w) : AE M (fun r => ¬T w r) := by
    have l : Region M (A w) := fun r => (d r).and (inCylD r (Num.const _))
    exact (escape_ae ad o h v l).imp (fun _ u b => b.2 (u b.1))
  apply (all_indices ad c k).imp
  intro r u p n
  have g : Escape G v (A (Cyl r n)) r :=
    byContradiction (fun q => u ⟨_,⟨p,own _ _⟩,q⟩)
  obtain ⟨s,⟨b,e⟩,m,t⟩ := g
  refine ⟨s,b,agreeCyl e,m,t,fun i => t ?_⟩
  exact ((join_r _ _).trans ((degree_eq _ _).mp i).1).trans
    (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))

def Diverges (G : M.obj) (τ : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (r : Real M) :=
  ∀ b, ∃ j, b ≤ j ∧ D₀ 0 (τ 0 r) (Root G r) (Cyl r j) ≠ bit r j

theorem divergesD (G : M.obj) (t : Indices M τ) (d : PredictorD M D₀) :
    Region M (Diverges G τ D₀) := by
  intro Γ A r a
  apply D.allN; apply D.exN
  let b := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (b.le j).and ((d (Num.const _) (t (Num.const _) a.up.up) (rootD G a.up.up)
    (cylD a.up.up j)).eq (bitD a.up.up j)).neg

def Active (x E : Real M) (G : M.obj) (P : Real M → Prop)
    (τ : N M → Real M → N M) (D₀ : N M → N M → Real M → N M → N M) (r : Real M) :=
  P r ∧ Orbit x (Residue P G x E 1) r ∧ Diverges G τ D₀ r

theorem joint_escape (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : ¬Eventual G 1)
    (z : Real M) (d : Region M P) (t : Indices M τ) (a : PredictorD M D₀) :
    let R := Active x E₀ G P τ D₀
    AE M (fun r => P r → R r ∧ ∀ n, ∃ s, R s ∧ Agree r s n ∧ Root G r = Root G s ∧
      ¬TLe r (join (join x z) s) ∧ degree (join x r) ≠ degree (join x s)) := by
  let R := Active x E₀ G P τ D₀
  have b : Region M R := fun r =>
    (d r).and (((coded_core ad o d).1 r).and (divergesD G t a r))
  obtain ⟨W,w,p⟩ := (coded_core ad o d).2
  have c := ((outside_small ad w).imp p).both (no_prediction ad o h t a)
  apply (c.both (close_escape ad o h z b)).imp
  exact fun _ u l => ⟨⟨l,u.1⟩,u.2 ⟨l,u.1⟩⟩

end IU223FO.Fixed
