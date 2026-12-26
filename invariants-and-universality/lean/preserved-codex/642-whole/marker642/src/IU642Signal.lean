import IU642Track

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


/-- The fraction a/s is squeezed to arbitrary precision, with bounded
additive errors before division. For divergent s these errors disappear.
Using signed endpoints (r-v)/(2q) avoids subtraction in the model. -/
def Settles (a s : Fn M) := ∀ i : N M, ∃ r v : N M,
  (r ⊙ s) ≼ₕ ((v ⊙ s) ⊹ ((den i + den i) ⊙ a)) ∧
  ((v ⊙ s) ⊹ ((den i + den i) ⊙ a)) ≼ₕ ((r+2) ⊙ s)

/-- Here s is twice the total odd mass. The three odd fractions
are 1-2a/s, 1-2b/s, 1-2c/s. We decode the maximum using the minimum
distance fraction. Values outside the Cantor code use the default. -/
def Signal (r : Real M) (a b c : Fn M) :=
  let s := a ⊹ b ⊹ c
  Large s ∧ Settles b s ∧ Settles c s ∧ ∀ i,
    (codeNum r i ⊙ s) ≼ₕ (den i ⊙ a) ∧
    (codeNum r i ⊙ s) ≼ₕ (den i ⊙ b) ∧
    (codeNum r i ⊙ s) ≼ₕ (den i ⊙ c) ∧
    (den i ⊙ a) ≼ₕ ((codeNum r i + 1) ⊙ s)

variable {a b c s : Fn M} {r x y z : Real M}

theorem Bdd.reduce {p : N M} (hp : 0 < p) (u : (p ⊙ a) ≼ₕ (p ⊙ b)) : a ≼ₕ b := by
  obtain ⟨k,q⟩ := u
  refine ⟨k,fun n => ?_⟩
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add]
  apply ll (q n)
  apply monoR
  simpa only [one_mul] using (show 1 * (k * fac n) ≤ p*(k*fac n) from
    mulMono (Sle.mpr hp) _)

theorem minBound (e : s = a ⊹ b ⊹ c)
    (u : (16 ⊙ a) ≼ₕ ((2+1) ⊙ s)) (v : c ≼ₕ b) : a ≼ₕ b := by
  subst s
  obtain ⟨k,h⟩ := u.chain (((br (a ⊹ b)).add v).scale (2+1))
  apply Bdd.reduce (p:=6) (by rw [show (6:N M) = 5+1 by ring,addOne];exact sPos _)
  refine ⟨k, fun n => ?_⟩
  apply (add_le_add_iff_left (3*a n)).mp
  calc
    _ ≤ 16*a n := by
      change 3*a n + 6*a n ≤ _
      rw [show 16*a n = 3*a n + 6*a n + 7*a n by ring]
      exact leP _ _
    _ ≤ (2+1)*(a n + b n + b n) + k*fac n := h _
    _ = _ := by unfold timesBy; ring

theorem sameLimit (e : s = a ⊹ b ⊹ c)
    (h : ∀ i, (codeNum r i ⊙ s) ≼ₕ (den i ⊙ a) ∧
      (den i ⊙ a) ≼ₕ ((codeNum r i+1) ⊙ s))
    (v : b ≼ₕ c) (w : c ≼ₕ b) : Settles b s := by
  intro i
  let p := codeNum r i
  let q := den i
  refine ⟨q,p+1,?_,?_⟩
  · have u := (h i).2.add (((br b).add w).scale q)
    have f : (den i ⊙ a ⊹ q ⊙ (b ⊹ c)) = q ⊙ s := by
      rw [e]; funext n; simp only [timesBy,more,q]; ring
    have g : (codeNum r i + 1) ⊙ s ⊹ q ⊙ (b ⊹ b) =
        (p+1) ⊙ s ⊹ (den i+den i) ⊙ b := by
      funext n; simp only [timesBy,more,p,q]; ring
    rwa [f,g] at u
  have u := ((h i).1.add (((br b).add v).scale q)).add (br s)
  have f : (codeNum r i ⊙ s ⊹ q ⊙ (b ⊹ b) ⊹ s) =
      (p+1) ⊙ s ⊹ (den i+den i) ⊙ b := by
    funext n; simp only [timesBy,more,q,p]; ring
  have g : (den i ⊙ a ⊹ q ⊙ (b ⊹ c) ⊹ s) = (q+1) ⊙ s := by
    rw [e]; funext n; simp only [timesBy,more,q]; ring
  rw [f,g] at u
  exact u.chain (bdd_of (fun n => mulMono (monoR q (by rw [twoDef];exact leP _ _)) (s n)))

theorem signalOf (v : b ≼ₕ c) (w : c ≼ₕ b)
    (l : Large (a ⊹ b ⊹ c))
    (h : ∀ i, (codeNum r i ⊙ (a ⊹ b ⊹ c)) ≼ₕ (den i ⊙ a) ∧
      (den i ⊙ a) ≼ₕ ((codeNum r i+1) ⊙ (a ⊹ b ⊹ c))) :
    Signal r a b c := by
  have u := (h 0).2
  rw [den0,code0] at u
  have e : (a ⊹ b ⊹ c) = (a ⊹ c ⊹ b) := by funext n; exact add_right_comm _ _ _
  exact ⟨l,sameLimit rfl h v w,sameLimit e h w v,fun i =>
    ⟨(h i).1,(h i).1.chain ((minBound rfl u w).scale _),
      (h i).1.chain ((minBound e u v).scale _),(h i).2⟩⟩

theorem Signal.apart (h : Signal r a b c) : Large a ∧ Large b ∧ Large c := by
  have u := h.1.scale (codeBounds r 0).1
  obtain ⟨p,q,t,_⟩ := h.2.2.2 0
  exact ⟨(u.up p).descaled,(u.up q).descaled,(u.up t).descaled⟩

theorem realize {m t : Fn M} (tree : Tree m t) (red : Reduces t)
    (acc : ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y))
    (h : Moves r x y z) :
    Signal r (num (tableMap t y) (tableMap t z)) (num (tableMap t x) (tableMap t z))
      (num (tableMap t x) (tableMap t y)) := by
  have a := trackPair tree (fun n => acc n y z)
  have b := trackPair tree (fun n => acc n x z)
  have c := trackPair tree (fun n => acc n x y)
  have s := (a.add b).add c
  obtain ⟨u,v⟩ := h.balanced
  apply signalOf (Track.send tree b c u) (Track.send tree c b v)
  · have la := (signalOf u v h.large h.limits).apart.1
    have ld := massLarge.mpr (mt (red y z).mpr (massLarge.mp la))
    exact ld.up (bdd_of (fun _ => ll (leP _ _) (leP _ _)))
  intro i
  exact ⟨Track.send tree (s.scale _) (a.scale _) (h.limits i).1,
    Track.send tree (a.scale _) (s.scale _) (h.limits i).2⟩
end IU823FO.CM642
