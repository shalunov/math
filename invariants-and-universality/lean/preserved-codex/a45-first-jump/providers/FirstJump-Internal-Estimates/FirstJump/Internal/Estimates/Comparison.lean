import FirstJump.Internal.Estimates.Sample

/-! Data for a signed comparison on a common finite refinement. No
assumption about selected integrals occurs in the conditional inequality.
The two comparison arrays need only approximate the desired scores. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open Dyad

structure Table (M : Model.{u}) where
  R : N M
  B : N M
  U : N M
  cr : Coins R
  cm : Coins B
  cu : Coins U
  D : Real M → Prop
  v : Real M → N M
  p : N M
  H : N M → N M → N M

namespace Table
variable {T : Real M → Real M} {q : Selector M} {t : Table M}
   {d C : N M} {F G : N M → N M → N M} {x y : Dyad M}

def test (t : Table M) := env t.cr t.D t.v t.H
def value (t : Table M) (q : Selector M) (F : N M → N M → N M) :=
  sample t.cr t.cu t.p q F

structure Certified (t : Table M) (T : Real M → Real M) (q : Selector M) (d C : N M) :
    Prop where
  decoder : Decoder t.cr t.cm T t.D t.v
  read : q.l ≤ t.cr.width
  weights : Matrix t.H
  cost : Budget t.cm t.cu t.p d C t.H

theorem Certified.meas (h : t.Certified T q d C) : Matrix t.test :=
  Matrix.env' h.weights t.cr h.decoder.region h.decoder.measured

theorem Certified.joint {Z : Real M → Real M} {a : Dyad M}
    (h : t.Certified T q d C) (law : Joint T Z a) (hz : q.Matches Z) :
    t.value q t.test ≤ ⟨times a.num C,d⟩ := by
  unfold value test
  rw [env_price]
  exact joint_price h.decoder law h.read hz h.weights h.cost

theorem Certified.marginal {a : Dyad M} (h : t.Certified T q d C) (law : Marginal T a) :
    t.value q t.test ≤ ⟨stretch (times a.num C) q.k,d⟩ := by
  unfold value test
  rw [env_price]
  exact marginal_price h.decoder law h.read h.weights h.cost

def Le (t : Table M) (F G : N M → N M → N M) :=
  ∀ i j, i < t.R → j < t.U → F i j ≤ G i j

def Signed (t : Table M) (F G : N M → N M → N M) :=
  t.Le F (fun i j => plus (G i j) (t.test i j)) ∧
  t.Le G (fun i j => plus (F i j) (t.test i j))

theorem signed_score (f : Matrix F) (g : Matrix G) (w : Matrix t.test)
    (l : t.Signed F G) (q : Selector M) :
    Close (t.value q F) (t.value q G) (t.value q t.test) :=
  ⟨sample_drift f g w l.1,sample_drift g f w l.2⟩

end Table

variable {T Z : Real M → Real M} {q : Selector M}
   {d C : N M} {F G : N M → N M → N M} {x y a : Dyad M}

def Change (T : Real M → Real M) (q : Selector M) (d C : N M) (x y : Dyad M) :=
  ∃ t : Table M, t.Certified T q d C ∧ ∃ F G, Matrix F ∧ Matrix G ∧
    t.Signed F G ∧ Close x (t.value q F) (unit (S d)) ∧ Close y (t.value q G) (unit (S d))

def Initial (T : Real M → Real M) (q : Selector M) (n C : N M) (x : Dyad M) :=
  ∃ t : Table M, t.Certified T q n C ∧ ∃ F, Matrix F ∧
    t.Le F t.test ∧ Close x (t.value q F) (unit n)

def Restrict (q : Selector M) (x y : Dyad M) :=
  ∀ k, ∃ t : Table M, ∃ F G, Matrix F ∧ Matrix G ∧ t.Le F G ∧
    Close x (t.value q F) (unit k) ∧ Close y (t.value q G) (unit k)

theorem add_cost {a : Dyad M} (h : a ≤ (⟨C,d⟩ : Dyad M) + unit d) :
    a ≤ ⟨plus C 1,d⟩ :=
  le_le h ((((Dyad.own (⟨C,d⟩ : Dyad M)).add (Dyad.own (unit d))).le (Dyad.own ⟨plus C 1,d⟩)).mpr (refl _))

theorem transport {a b e : Dyad M} (u : x ≤ a + unit (S d))
    (v : b ≤ y + unit (S d)) (g : a ≤ b+e) : x ≤ (y+e)+unit d := by
  have q := le_le g (le_le (mono v (le_self _))
    (le_le (assoc _ _ _) (le_le (mono (le_self _) (swap _ _)) (assoc' _ _ _))))
  exact le_le u (le_le (mono q (le_self _))
    (le_le (assoc _ _ _) (mono (le_self _) (two_halves _))))

theorem Restrict.le (h : Restrict q x y) : x ≤ y := by
  apply close_le
  intro k
  obtain ⟨t,F,G,f,g,l,u,v⟩ := h (S k)
  have e := le_le (sample_le (cr:=t.cr) (cu:=t.cu) (p:=t.p) (q:=q) f g l) v.2
  exact le_le u.1 (le_le (mono e (le_self _))
    (le_le (assoc _ _ _) (mono (le_self _) (two_halves _))))

theorem Change.bound (h : Change T q d C x y) {b : N M}
    (price : ∀ t : Table M, t.Certified T q d C → t.value q t.test ≤ ⟨b,d⟩) :
    Close x y ⟨plus b 1,d⟩ := by
  obtain ⟨t,w,F,G,f,g,l,u,v⟩ := h
  have e := (Table.signed_score f g w.meas l q).enlarge (price t w)
  have a : (⟨b,d⟩ : Dyad M) + unit d ≤ ⟨plus b 1,d⟩ := add_cost (le_self _)
  exact ⟨le_le (transport u.1 v.2 e.1) (le_le (assoc _ _ _) (mono (le_self _) a)),
    le_le (transport v.1 u.2 e.2) (le_le (assoc _ _ _) (mono (le_self _) a))⟩

theorem Change.joint (h : Change T q d C x y) (law : Joint T Z a) (z : q.Matches Z) :
    Close x y ⟨plus (times a.num C) 1,d⟩ := h.bound (fun _ c => c.joint law z)

theorem Change.marginal (h : Change T q d C x y) (law : Marginal T a) :
    Close x y ⟨plus (stretch (times a.num C) q.k) 1,d⟩ :=
  h.bound (fun _ c => c.marginal law)

theorem Initial.joint (h : Initial T q d C x) (law : Joint T Z a) (z : q.Matches Z) :
    x ≤ ⟨plus (times a.num C) 1,d⟩ := by
  obtain ⟨t,w,F,f,l,e⟩ := h
  apply add_cost
  exact le_le e.1 (mono (le_le (sample_le f w.meas l) (w.joint law z)) (le_self _))

end FirstJump.Internal.Estimates
