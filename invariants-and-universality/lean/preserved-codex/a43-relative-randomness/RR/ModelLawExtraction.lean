import RR.ModelUniformGap
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

open Joint OpenMass Representation

def Missing (B : Real M) (u l : Fn M) (V : N M → Real M) (k n h : N M) :=
  ∀ v d, n ≤ d → extent (S n) h ≤ d →
    ∀ f g, Inside f → Inside g → Lists (Level (S d)) (pow (S d)) f →
      Lists (Outside (S d) (plus n v)) (pow (plus (S d) (plus n v))) g →
      ∃ m j, k ≤ m ∧ m < n ∧
        Gap (testRow B (reader M) f g (ev k) (plus n v) m h)
          u (V m) (plus (S d) (plus n v)) h m j (l m)

theorem missing {B : Real M} {V : N M → Real M} (w : Inside f)
    (bad : BrokenGrid B (reader M) f g V k n h) : Missing B f g V k n h := by
  intro v d a b f g c r i z
  obtain ⟨m,p,t,j,_,_,u,v,y⟩ := bad _ _ a b f g c r i z
  exact ⟨m,j,p,t,uniform_gap w c r v u y⟩

def LawGap (b W U : Real M) (f : Fn M) (k : N M) :=
  ∀ (l : Fn M) (V : N M → Real M) (p : Op M),
    Computes (Null M) l →
    (∀ n e, e < l n → ∀ x, Coordinates (draw W e x)) →
    (∀ n j e, e < l n → ∀ x, OpenAt (V n) (cp j e) x →
      ∃ i a, UnderBump (record f) (draw W e x) j i a) →
    Rows (Listing.run p (record f)) (fun n => law b (V n)) →
    ∃ n H, S (S k) ≤ n ∧ ∀ h, H ≤ h → Missing (law b U) f l V (S (S k)) n h

theorem uniform_law_gap {b W U : Real M} (v : Inside f) (s : Residual b W U f k) :
    LawGap b W U f k := by
  intro l V p t r a q
  obtain ⟨n,H,j,y⟩ := s l V p t r a q
  exact ⟨n,H,j,fun h b => missing v (y h b)⟩

/-- The first alternative is the literal output of the extraction
contract. In the other alternative an actual represented point and a
strict numerical separation are obtained at every sufficiently fine
common grid. No hypothesis about a law fixed point is imposed. -/
theorem law_extraction (ad : AD M) (b W : Real M) :
    ∃ U, Catalog W U ∧
    let B := law b U
    let q := reader M
    let a := name B q
    ∃ D, Field (fun x => (a x).v) ∧ Small D ∧
      (∀ x, ¬AllOpen D x → TLe b (a x) ∧ TLe x (a x)) ∧
      (∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y → degree (a x) = degree (a y)) ∧
      ∀ (g : Real M → Real M) (E R : Real M), Field (fun x => (g x).v) → Small E →
        (∀ x, ¬AllOpen E x → ¬AllOpen D x) →
        (∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x)) →
        Positive (fun x => ¬AllOpen E x ∧ Recovers g R x) →
        (∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r) ∨
        (Below B R ∧ ¬Below R B ∧
        ∃ f : Fn M, Brackets f ∧ Cube f ∧ Coordinates (record f) ∧
          Below (record f) R ∧ Below R (record f) ∧ Below B (record f) ∧ ¬Below (record f) B ∧
          ∀ k, ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k → LawGap b W U f k) := by
  obtain ⟨U,cat,D,h,d,y,z,t⟩ := represented_extraction ad b W
  refine ⟨U,cat,D,h,d,y,z,fun g E R r s v e a => ?_⟩
  rcases t g E R r s v e a with o|⟨l,p,f,u,c,q,j,i,m,n,x⟩
  · exact .inl o
  exact .inr ⟨l,p,f,u,c,q,j,i,m,n,fun k b => uniform_law_gap u.inside (x k b)⟩

end RR.Internal.Energy
