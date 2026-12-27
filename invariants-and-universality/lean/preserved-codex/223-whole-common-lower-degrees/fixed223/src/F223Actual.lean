import F223Unlisted
import F223Terminal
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

def equalOutput (Y : M.obj) (x : Real M) (P : Real M → Prop) (r s : Real M) :=
  P s ∧ Project.value Y x s = Project.value Y x r

def wide (Y : M.obj) (x : Real M) :=
  ∀ P, Region M P → AE M (fun r => P r → escapesLists (equalOutput Y x P r))

theorem unlisted_output (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x)
    (n : ¬charged Y x (degree x)) : wide Y x := by
  obtain ⟨G,C,E,o,a⟩ := anchor ad f d n
  intro P p
  let Q := fun r => P r ∧ ¬AllOpen E r
  have t : Region M Q := fun r => (p r).and (allOpenD (RV.const E) r).neg
  apply ((outside_small ad o.small).both (unlisted_ae ad o t)).imp
  intro r h u B
  obtain ⟨s,⟨⟨k,v⟩,b⟩,g⟩ := h.2 ⟨u,h.1⟩ B
  have i := (a _ _ (good_value o.borel v)).1
  have j := (a _ _ (good_value o.borel h.1)).1
  exact ⟨s,⟨k,i.symm.trans ((congrArg degree b).trans j)⟩,g⟩

def recovers (Y : M.obj) (x : Real M) :=
  AE M (fun z => Cone M (join x z) (Project.value Y x z))

theorem diffuse_extensions (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x) :
    AE M (fun u => DiffuseLaw Y (join x u)) := by
  apply (diffuse_rebase ad (graphOne_unary f) x (graphOne_diffuse h)).imp
  intro u t d
  apply (t d).imp
  intro v z k
  exact z (by rw [out,graphOne_at,single_mem]; exact k.symm)

theorem charged_extensions (ad : AD M) (Y : M.obj) (x : Real M)
    (h : AE M (fun u => charged Y (join x u) (degree (join x u)))) : recovers Y x := by
  have p : AE M (fun u => Above (graphOne M Y) (join x u)) := by
    apply h.imp
    intro u v
    apply ((charged_iff ad _ _ _).mp v).imp
    intro z t d e
    rw [out,graphOne_at,single_mem] at e
    exact e.symm ▸ (lower_degree _ _).mp t
  apply (combine ad _ x p).imp
  exact fun z k => k _ (by rw [out,graphOne_at,single_mem]; rfl)

theorem uncharged_extensions (ad : AD M) (h : ¬recovers Y x) :
    AE M (fun u => ¬charged Y (join x u) (degree (join x u))) := by
  let P := fun t => charged Y (join x (row M t M.empty)) (degree (join x (row M t M.empty)))
  have d : D (base M) P := by unfold P charged Positive IU222FO.row; cp223
  have e := zero_one_of_ad M ad (finite_countable (single_fin M M.empty)) P d
  have i := e (by
    intro r t _ _ c
    have g := jcong (x:=x) rfl (tail_degree (c M.empty (single_mem.mpr rfl)))
    unfold P charged
    rw [g]
    have eq : (fun z => Lower M (degree (join x (row M t M.empty)))
        (read M Y (degree (join (join x (row M r M.empty)) (row M z M.empty))))) =
        (fun z => Lower M (degree (join x (row M t M.empty)))
        (read M Y (degree (join (join x (row M t M.empty)) (row M z M.empty))))) := by
      funext z
      rw [jcong (p:=row M z M.empty) g rfl]
    rw [eq])
  have v : ¬Positive M (single M M.empty) P :=
    fun k => k (i.resolve_left (fun t => h (charged_extensions ad _ _ t)))
  exact not_not.mp (mt pos_iff.mpr v)

end IU223FO.Fixed
