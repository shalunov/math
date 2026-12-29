import RR.ModelSafeRound
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {f l v : Fn M} {Z B b R W U : Real M} {V : N M → Real M} {p : Op M}

def Saving (f l v : Fn M) (V : N M → Real M) (R t : Real M) (p : Op M) :=
  ∀ n, ∃ j a k, a < pow k ∧ Ceiling (V n) (l n) j (plus (v n) k) a ∧
    ∀ r, Close f (safe (focus p) R t r n) j

/-- The only positive oracle access required here is to strict affine
comparisons of all the mass rows. The small ball is common to all
selected indices at n and includes the exceptional grid extensions. -/
theorem rounded_law (h : Brackets f) (c : Cube f) (z : Below (record f) R)
    (L : Computes (Null M) l) (D : Computes (Null M) v)
    (w : Rows (Listing.run p (record f)) (fun n => law b (V n)))
    (u : ∀ n, Vanishes (V n) (l n)) :
    ∃ (q : Op M) (E t : Real M), Small E ∧
      (∀ r, ¬AllOpen E r → Single (focus q) R r) ∧ Saving f l v V R t q := by
  have a (n) := common_ball h c (u n) (v n) b
  have g (n) : ∃ j, Hits (guide L D p) (record f) (cp n j) := by
    obtain ⟨j,d⟩ := (a n).1
    exact ⟨j,(guide_spec L D w n j).mpr d⟩
  obtain ⟨q,E,y,m⟩ := choose_rounded h c z g
  obtain ⟨t,_,e⟩ := meet_good y R 0
  have s := fun x d => (m x d).1
  refine ⟨q,E,t,y,s,fun n => ?_⟩
  obtain ⟨j,a,k,d,o,r⟩ := (a n).2
  refine ⟨j,a,k,d,o,fun x => safe_all y s e (P:=fun w => Close f w j) ?_ x⟩
  intro x r₀
  obtain ⟨i,b₀,b₁,b₂⟩ := (m x r₀).2 n
  exact r _ _ b₀ ((guide_spec L D w n i).mp b₁) b₂

theorem rounded_bumps (h : Brackets f) (c : Cube f) (z : Below (record f) R)
    (r : Below R (record f)) (a : Below (law b U) B) (y : ¬Below R B)
    (L : Computes (Null M) l) (D : Computes (Null M) v)
    (cat : Catalog W U) (samples : ∀ n e, e < l n → ∀ x, Coordinates (draw W e x))
    (s : ∀ n j e, e < l n → ∀ x, OpenAt (V n) (cp j e) x →
      ∃ i u, UnderBump (record f) (draw W e x) j i u)
    (w : Rows (Listing.run p (record f)) (fun n => law b (V n))) :
    ∃ (q : Op M) (E t : Real M), Small E ∧
      (∀ x, ¬AllOpen E x → Single (focus q) R x) ∧ Saving f l v V R t q :=
  rounded_law h c z L D w (fun n => bump_vanishes cat (coordinates h) (samples n) r a y (s n))

end RR.Internal.Rounding
