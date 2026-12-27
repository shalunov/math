import F223Fiber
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

def BoundedFibers (G : M.obj) (z : Real M) (P : Real M → Prop) :=
  ∀ r, P r → ∀ s, P s → Root G r = Root G s → TLe r (join z s)

theorem compact_predicts {W : Real M} (ad : AD M) (o : Obstruction x 1 G C₀ E₀)
    (v : ∀ i b, StableOn W (fun r => bit (Root G r) i = b))
    (g : ∀ r, ¬OpenAt W 0 r → ¬AllOpen E₀ r)
    (p : ¬AE M (fun r => ¬¬OpenAt W 0 r))
    (a : BoundedFibers G z₀ (fun r => ¬OpenAt W 0 r)) : Eventual G 1 := by
  let z := join x z₀
  apply inverse_predicts (viaD W G z) (fun _ _ _ _ => via_unique)
  have d : Region M (fun r => ¬OpenAt W 0 r) := fun r => (openR W 0 r).neg
  apply ((outside_small ad o.small).both (saturate ad x d p)).imp
  rintro r ⟨e,t,h,q⟩
  obtain ⟨s,w,u⟩ := first_exists v h
  have j : Edge x E₀ r t := ⟨e,g t h,q.symm⟩
  obtain ⟨l,y⟩ := matching o j (next _)
  rw [(ltS.mp l).resolve_right (lt0 _)] at y
  have b : TLe (Root G s) (Root G r) := by
    rw [u]
    exact ((degree_eq _ _).mp y).2
  have k : TLe r (join z s) := by
    have f := a t h s w.1.1 u.symm
    have i := ((degree_eq _ _).mp q).2
    exact ((join_r _ _).trans i).trans (join_le ((join_l _ _).trans (join_l _ _))
      (f.trans (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))))
  obtain ⟨c,b⟩ := (tLe_iff_certificates _ _).mp b
  obtain ⟨f,k⟩ := (tLe_iff_certificates _ _).mp k
  exact ⟨cp c f,s,w,by rw [lo_cp]; exact b,by rw [hi_cp]; exact k⟩

theorem null_iff (ad : AD M) (d : Region M P) :
    AE M (fun r => ¬P r) ↔ Vanishes P := by
  rw [raw_law ad (P:=fun r => ¬P r) (fun r => (d r).neg)]
  exact ⟨fun h k => (h k).sub (fun _ => not_not.mpr),
    fun h k => (h k).sub (fun _ => not_not.mp)⟩

/-- Only a positive definable restriction is needed. Its fibers may
contain many different input reals. A fixed auxiliary real may be
used in the bound. -/
theorem bounded_predicts (ad : AD M) (o : Obstruction x 1 G C₀ E₀)
    (d : Region M P) (p : ¬AE M (fun r => ¬P r)) (a : BoundedFibers G z₀ P) :
    Eventual G 1 := by
  let R := fun r => P r ∧ ¬AllOpen E₀ r
  have rd : Region M R := fun r => (d r).and (allOpenD (RV.const _) r).neg
  have b : ¬Vanishes R := by
    intro h
    apply p
    exact (((null_iff ad rd).mpr h).both (outside_small ad o.small)).imp
      (fun _ y v => y.1 ⟨v,y.2⟩)
  obtain ⟨k,l⟩ := not_forall.mp b
  obtain ⟨W,u,t,v,_⟩ := stable_core ad rd (rootD G)
    (J:=fun _ => 0) (fun _ => Num.const _) (S k)
  have good : Region M (fun r => ¬OpenAt W 0 r) := fun r => (openR W 0 r).neg
  apply compact_predicts (z₀:=z₀) ad o v (fun r h => (t r h).2) _
    (fun r h s g => a r (t r h).1 s (t s g).1)
  intro bad
  apply l
  exact (u.either ((null_iff ad good).mp bad (S k))).sub
    (fun r h => (em (OpenAt W 0 r)).elim (fun e => .inl ⟨h,e⟩) Or.inr)

end IU223FO.Fixed
