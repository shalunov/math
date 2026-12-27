import F223Diagonal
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

def escapesLists (P : Real M → Prop) :=
  ∀ B : M.obj, ∃ s, P s ∧ ∀ j : N M, s ≠ IU222FO.row M B j.v

theorem escapes_not_listed (h : escapesLists P) (g : M.obj) : ¬IU222FO.Lists M g P := by
  intro t
  obtain ⟨s,p,v⟩ := h g
  obtain ⟨j,u⟩ := (t.2 s).mp p
  exact v j (by rw [IU222FO.row,seq_read t.1 j u,view_eq])

theorem escapesListsD (G : M.obj) (d : Region M P) :
    Region M (fun r => escapesLists (sameRoot G P r)) := by
  intro Γ A r a
  apply D.all; apply D.exR
  let b := V.last A
  let s := RV.view (V.last A.up)
  apply ((d s).and (sameD (rootD G s) (rootD G a.up.up))).and
  apply D.allN
  let j := Num.norm (V.last A.up.up)
  exact (sameD s.up (RV.view (b.up.up.rd j.v))).neg

theorem escapes_closed {W : Real M} (v : ∀ i b, StableOn W (fun r => bit (Root G r) i = b))
    (a : Region M P) (t : ∀ r, P r → ¬OpenAt W 0 r)
    (u : P r₀) (c : crowdedFiber (sameRoot G P r₀)) :
    escapesLists (Fiber W G (Root G r₀)) := by
  have d : Region M (sameRoot G P r₀) := fun r =>
    (a r).and (sameD (rootD G r) (RV.const _))
  intro B
  obtain ⟨r,b,f⟩ := diagonal d ⟨r₀,u,rfl⟩ c B
  have h : ¬OpenAt W 0 r := by
    intro o
    obtain ⟨n,e⟩ := openO _ _ _ o
    obtain ⟨s,⟨l,_⟩,w⟩ := b n
    exact t _ l (e s w)
  refine ⟨r,⟨h,Real.by_bit (fun i => ?_)⟩,f⟩
  obtain ⟨n,e⟩ := v i _ r h rfl
  obtain ⟨s,⟨l,g⟩,w⟩ := b n
  exact (e s (t s l) w).symm.trans (congrArg (fun z => bit z i) g)

theorem escapes_on_compact {W : Real M} (ad : AD M) (o : Obstruction x 1 G C₀ E₀)
    (v : ∀ i b, StableOn W (fun r => bit (Root G r) i = b)) :
    AE M (fun r => ¬OpenAt W 0 r → escapesLists (Fiber W G (Root G r))) := by
  have d : Region M (fun r => ¬OpenAt W 0 r) := fun r => (openR W 0 r).neg
  obtain ⟨H,a⟩ := envelopes_of_ad (P:=fun r => ¬OpenAt W 0 r) ad G d
  apply (crowded_ae (P:=fun r => ¬OpenAt W 0 r) ad o d a).imp
  exact fun r k h => escapes_closed v (prunedD (P:=fun r => ¬OpenAt W 0 r) G H d) (fun _ t => t.1) (k h).1 (k h).2

/-- On *every* internally definable restriction, almost every point of
the restriction has an observation fiber escaping every internal list.
The list may depend on the point, with no uniform choice hypothesis. -/
theorem unlisted_ae (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (d : Region M P) :
    AE M (fun r => P r → escapesLists (sameRoot G P r)) := by
  have a : Region M (fun r => P r → escapesLists (sameRoot G P r)) :=
    fun r => (d r).imp (escapesListsD G d r)
  apply (raw_law ad a).mpr
  intro k
  obtain ⟨W,t,e,v,_⟩ := stable_core ad d (rootD G)
    (J:=fun _ => 0) (fun _ => Num.const _) (S k)
  have q : Region M (fun r => ¬OpenAt W 0 r → escapesLists (Fiber W G (Root G r))) :=
    fun r => (openR W 0 r).neg.imp (escapesListsD G
      (P:=fun s => ¬OpenAt W 0 s) (fun s => (openR W 0 s).neg) r)
  have y := (raw_law ad q).mp (escapes_on_compact ad o v) (S k)
  apply (t.either y).sub
  intro r g
  have p : P r := byContradiction (fun l => g fun h => (l h).elim)
  by_cases b : OpenAt W 0 r
  · exact .inl ⟨p,b⟩
  right
  intro z
  apply g
  intro _ B
  obtain ⟨s,⟨i,w⟩,u⟩ := z b B
  exact ⟨s,⟨e _ i,w⟩,u⟩

end IU223FO.Fixed
