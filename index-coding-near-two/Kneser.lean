module

public import Cyclic
public import Tiles

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

variable {d n m : ℕ}

lemma kneser_lower (h : Resource G R) (hd : 0 < d) (hn : 2*d ≤ n)
    (p : Tile d n → I)
    (miss : ∀ (s t : Tile d n), Disjoint s.pts t.pts → Missing G (p s) (p t))
    {C : ℝ} (cost : ∀ S : Finset I, (∀ x ∈ S, ∃ s, x = p s) → h.val S ≤ C) :
    (n:ℝ) ≤ d * C := by
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases hl : n-2*d ≤ d
    · let f := fun i => p (Tile.arc hd hn i)
      have he : (2:ℝ)*d + ((n-2*d:ℕ):ℝ) ≤ d * C := by
        apply Windows.lower h f hd hl (show 0 < n by omega)
        · intro i
          exact congrArg p (Tile.period hd hn i)
        · intro i j hj
          exact miss _ _ (Tile.arc_disjoint hd hn i j hj)
        · intro S hS
          apply cost
          intro x hx
          obtain ⟨i,hi⟩ := hS x hx
          exact ⟨_,hi⟩
      rw [Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat] at he
      linarith
    · let q : Tile d (n-d) → I := fun s => p (s.push (Nat.sub_le _ _))
      let v := p (Tile.top (show d ≤ n by omega))
      have hq : (↑(n-d:ℕ):ℝ) ≤ d * (C-1) := by
        apply ih (n-d) (by omega) (by omega) q (fun s t h => miss _ _ h)
        intro S hS
        have hM (x : I) (hx : x ∈ S) : Missing G v x := by
          obtain ⟨s,rfl⟩ := hS x hx
          exact miss _ _ (Tile.top_disjoint _ s)
        rw [le_sub_iff_add_le,← h.isolated (i:=v) (fun hv => (hM _ hv).1 rfl)
          (fun x hx => (hM _ hx).2)]
        apply cost
        intro x hx
        rcases mem_insert.mp hx with e|e
        · exact ⟨_,e⟩
        · obtain ⟨s,he⟩ := hS x e
          exact ⟨_,he⟩
      rw [Nat.cast_sub (by omega)] at hq
      linarith
end Index
