import F223Estimate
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

/-- Saturate a single input cell for equality of the actual observation. -/
def imageCell (G : M.obj) (P : Real M → Prop) (w : N M) (r : Real M) :=
  ∃ s, P s ∧ InCyl s w ∧ Root G s = Root G r

def miss (G : M.obj) (P : Real M → Prop) (w : N M) (V s : Real M) :=
  P s ∧ InCyl s w ∧ ∃ r, Root G s = Root G r ∧ ¬OpenAt V 0 r

def hull (G : M.obj) (P : Real M → Prop) (w : N M) (V : Real M) :=
  Vanishes (miss G P w V)

theorem imageCellD (G : M.obj) (d : Region M P) : ChoiceDef M (imageCell G P) := by
  intro Γ A w r i a
  apply D.exR
  let s := RV.view (V.last A)
  exact (d s).and ((inCylD s i.up).and (sameD (rootD G s) (rootD G a.up)))

theorem missD {w : Γ → N M} {v s : Γ → Real M} (G : M.obj) (d : Region M P)
    (i : Num A w) (a : RV A v) (b : RV A s) :
    D A (fun t => miss G P (w t) (v t) (s t)) := by
  apply (d b).and
  apply (inCylD b i).and
  apply D.exR
  let r := RV.view (V.last A)
  exact (sameD (rootD G b.up) (rootD G r)).and (openD a.up (Num.const _) r).neg

theorem missR (G : M.obj) (d : Region M P) (w : N M) (V : Real M) :
    Region M (miss G P w V) := fun s => missD G d (Num.const w) (RV.const V) s

theorem hullD (G : M.obj) (d : Region M P) : ChoiceDef M (hull G P) := by
  intro Γ A w v i a
  apply D.allN
  exact thinD (Q:=fun t => miss G P (w t.1) (v t.1)) (Num.norm (V.last A))
    (missD G d i.up.up.up a.up.up.up (RV.view (V.last _)))

theorem hull_ae (ad : AD M) (d : Region M P) (w : N M) (V : Real M) :
    hull G P w V ↔ AE M (fun s => ¬miss G P w V s) :=
  (null_iff ad (missR G d w V)).symm

theorem hull_available (G : M.obj) (d : Region M P) (ad : AD M) (w : N M) :
    ∃ U, hull G P w U := by
  obtain ⟨U,t⟩ := all_open M
  refine ⟨U,(hull_ae ad d w U).mpr ?_⟩
  exact ae_all (fun _ ⟨_,_,r,_,h⟩ => h (t r))

theorem hull_excess {V W : Real M} (ad : AD M) (d : Region M P) (o : Optimal (hull G P w) n V)
    (v : hull G P w W) : Thin (fun r => OpenAt V 0 r ∧ ¬OpenAt W 0 r) n := by
  obtain ⟨T,t,h⟩ := shrink V 0 0 (openR W 0) (openO W 0)
  have p : hull G P w T := by
    apply (hull_ae ad d w T).mpr
    apply (((hull_ae ad d w V).mp o.1).both ((hull_ae ad d w W).mp v)).imp
    rintro s ⟨a,b⟩ ⟨l,k,r,e,u⟩
    exact u ((h r).mpr ⟨byContradiction (fun g => a ⟨l,k,r,e,g⟩),
      byContradiction (fun g => b ⟨l,k,r,e,g⟩)⟩)
  exact (approximate_thin o p t).sub (fun _ a => ⟨a.1,fun z => a.2 ((h _).mp z).2⟩)

end IU223FO.Fixed
