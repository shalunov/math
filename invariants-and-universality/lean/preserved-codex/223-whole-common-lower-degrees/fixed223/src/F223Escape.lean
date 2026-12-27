import F223Saturate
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

def Escape (G : M.obj) (z : Real M) (P : Real M → Prop) (r : Real M) :=
  ∃ s, P s ∧ Root G r = Root G s ∧ ¬TLe r (join z s)

theorem escapeD (G : M.obj) (z : Real M) (d : Region M P) : Region M (Escape G z P) := by
  intro Γ A r a
  apply D.exR
  let s := RV.view (V.last A)
  exact (d s).and ((sameD (rootD G a.up) (rootD G s)).and
    (D.TLe a.up ((RV.const _).join s)).neg)

/-- Failure of prediction forces actual collisions in every restriction,
even after allowing an arbitrary fixed real in the reduction. -/
theorem escape_ae (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : ¬Eventual G 1)
    (z : Real M) (d : Region M P) : AE M (fun r => P r → Escape G z P r) := by
  let R := fun r => P r ∧ ¬Escape G z P r
  have v : Region M R := fun r => (d r).and (escapeD G z d r).neg
  have k : AE M (fun r => ¬R r) := by
    apply byContradiction
    intro c
    exact h (bounded_predicts ad o v c (z₀:=z)
      (fun r a s b e => byContradiction (fun q => a.2 ⟨s,b.1,e,q⟩)))
  exact k.imp (fun _ u p => byContradiction fun e => u ⟨p,e⟩)

theorem all_indices {Z : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M Z)
    (h : ∀ i, AE M (fun r => ¬Z i r)) : AE M (fun r => ¬∃ i, Z i r) := by
  have v : Region M (fun r => ∃ i, Z i r) := by
    intro Γ A r a
    apply D.exN
    exact d (Num.norm (V.last A)) a.up
  apply (null_iff ad v).mpr
  exact fun k => thin_sum ad d (fun i =>
    (null_iff ad (P:=Z i) (fun r => d (Num.const _) r)).mp (h i) (plus k (S i)))

/-- A single numerical tag need only work on a positive set. When
the observed reals agree, the inputs in that tag class are equal. -/
theorem ticket_null (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : ¬Eventual G 1)
    (t : Indices M τ) (d : PredictorD M D₀) (i : N M) :
    AE M (fun r => ¬(Revealed G 1 τ D₀ r ∧ ticket G τ D₀ 0 r = i)) := by
  let P := fun r => Revealed G 1 τ D₀ r ∧ ticket G τ D₀ 0 r = i
  have a : Region M P := fun r => (revealedD G 1 t d r).and
    ((ticketD G t d (Num.const 0) r).eq (Num.const i))
  apply (escape_ae ad o h x a).imp
  intro r u v
  obtain ⟨s,q,g,f⟩ := u v
  have e : received G (ticket G τ D₀) 0 r = received G (ticket G τ D₀) 0 s := by
    change join (Root G r) (tag _) = join (Root G s) (tag _)
    rw [g,v.2,q.2]
  obtain rfl := ticket_injective t d (v.1 _ (next _)) (q.1 _ (next _)) e
  exact f (join_r _ _)

theorem no_prediction (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (h : ¬Eventual G 1)
    (t : Indices M τ) (d : PredictorD M D₀) :
    AE M (fun r => ∀ b, ∃ j, b ≤ j ∧ D₀ 0 (τ 0 r) (Root G r) (Cyl r j) ≠ bit r j) := by
  let Z := fun i r => Revealed G 1 τ D₀ r ∧ ticket G τ D₀ 0 r = i
  have p : ChoiceDef M Z := fun i r => (revealedD G 1 t d r).and
    ((ticketD G t d (Num.const _) r).eq i)
  apply (all_indices ad p (ticket_null ad o h t d)).imp
  intro r a b
  apply byContradiction
  intro c
  apply a
  refine ⟨_,?_,rfl⟩
  intro i l
  obtain rfl : i = 0 := (ltS.mp l).resolve_right (lt0 _)
  exact ⟨b,fun j g => byContradiction fun f => c ⟨j,g,f⟩⟩

end IU223FO.Fixed
