import F223Hull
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

def envelopes (G : M.obj) (P : Real M → Prop) (H : M.obj) :=
  ∀ i, Optimal (hull G P (lo i)) (hi i) (IU821FO.entry M H i)

def pruned (G : M.obj) (P : Real M → Prop) (H : M.obj) (r : Real M) :=
  P r ∧ ¬∃ i, miss G P (lo i) (IU821FO.entry M H i) r

theorem envelopes_of_ad (ad : AD M) (G : M.obj) (d : Region M P) :
    ∃ H, envelopes G P H :=
  optimize (F:=fun i => hull G P (lo i)) (r:=hi) ad
    (fun i v => hullD G d i.lo v) (graph_exists (Num.norm (V.root M)).hi)
    (fun i => hull_available G d ad (lo i))

theorem prunedD (G H : M.obj) (d : Region M P) : Region M (pruned G P H) := by
  intro Γ A r b
  apply (d b).and
  apply D.neg
  apply D.exN
  let i := Num.norm (V.last A)
  exact missD G d i.lo (entryD (V.const H) i) b.up

theorem pruned_full (ad : AD M) (d : Region M P) (v : envelopes G P H) :
    AE M (fun r => P r → pruned G P H r) := by
  let Z := fun i => miss G P (lo i) (IU821FO.entry M H i)
  have t : ChoiceDef M Z := fun i r => missD G d i.lo (entryD (V.const _) i) r
  have a (i) : AE M (fun r => ¬Z i r) := (hull_ae ad d _ _).mp (v i).1
  exact (all_indices ad t a).imp (fun _ h z => ⟨z,h⟩)

theorem pruned_open (h : imageCell G (pruned G P H) w r₀) (n : N M) :
    OpenAt (IU821FO.entry M H (cp w n)) 0 r₀ := by
  obtain ⟨s,⟨p,u⟩,a,e⟩ := h
  exact byContradiction fun z => u ⟨cp w n,by rw [lo_cp]; exact ⟨p,a,r₀,e,z⟩⟩

/-- The image of the retained part of each cell is minimal modulo
null sets for the actual observation law. All indices are internal. -/
theorem pruned_transfer (ad : AD M) (d : Region M P) (v : envelopes G P H)
    (e : Region M R) (u : AE M (fun r => P r → R r)) (w : N M) :
    AE M (fun r => ¬(imageCell G (pruned G P H) w r ∧ ¬imageCell G R w r)) := by
  have y : Region M (imageCell G R w) := fun r => imageCellD G e (Num.const _) r
  have t : Region M (fun r => imageCell G (pruned G P H) w r ∧ ¬imageCell G R w r) :=
    fun r => (imageCellD G (prunedD G H d) (Num.const _) r).and (y r).neg
  apply (null_iff ad t).mpr
  intro k
  obtain ⟨V,b,a⟩ := outer ad y (S k)
  have h : hull G P w V := by
    apply (hull_ae ad d w V).mpr
    apply u.imp
    rintro s l ⟨p,m,r,i,g⟩
    exact g (b r ⟨s,l p,m,i⟩)
  have z := v (cp w (S k))
  rw [lo_cp,hi_cp] at z
  apply ((hull_excess ad d z h).either a).sub
  intro r f
  by_cases l : OpenAt V 0 r
  · exact .inr ⟨l,f.2⟩
  exact .inl ⟨pruned_open f.1 (S k),l⟩

theorem all_cells (ad : AD M) (d : Region M P) (v : envelopes G P H)
    (e : Region M R) (u : AE M (fun r => P r → R r)) :
    AE M (fun r => ∀ w, imageCell G (pruned G P H) w r → imageCell G R w r) := by
  let Z := fun w r => imageCell G (pruned G P H) w r ∧ ¬imageCell G R w r
  have t : ChoiceDef M Z := fun i r => (imageCellD G (prunedD G H d) i r).and
    (imageCellD G e i r).neg
  apply (all_indices ad t (pruned_transfer ad d v e u)).imp
  exact fun _ h i l => byContradiction (fun q => h ⟨i,l,q⟩)

end IU223FO.Fixed
