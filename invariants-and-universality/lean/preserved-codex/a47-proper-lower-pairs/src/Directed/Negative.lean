import Directed.Multiply
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

def minus (q z : N M) := if z = 0 then 0 else IU823FO.cut q z

theorem minus_spec (h : i < k) :
    minus k i < k ∧ (plus i (minus k i) = 0 ∨ plus i (minus k i) = k) := by
  rcases casesN i with d|⟨m,d⟩
  · subst i
    exact ⟨by simpa [minus] using h,.inl (by simp [minus])⟩
  subst i
  obtain ⟨n,rfl⟩ := apart (.inr h : S m ≤ k)
  rw [minus,ite_eq_right (sn _),cut_plus]
  exact ⟨by rw [sp];exact ltS.mpr (leQ _ _),.inr rfl⟩

def negRow (g : Arithmetic M) (prime : Fn M) (r : N M) (x : Fn M) (n : N M) :=
  minus (prime r) (g.project (cp r (x (cell r n))))

theorem negPC (g : Arithmetic M) (prime : Fn M) (r : N M) (a : Computes o x₀) :
    Computes o (negRow g prime r x₀) :=
  let v := (g.projectPC o).ap ((kon r).pair (a.ap (((kon r).pair ident).pair (kon 0))))
  v.ifz (kon 0) ((kon (prime r)).cut v)

theorem graphPC (a : Computes o x₀) : Computes o (bit (code x₀)) := by
  have d : Computes o (codeFn x₀) :=
    (Check.eq (a.ap ident.left) ident.right).choose (kon 1) (kon 0)
  apply d.cong
  intro k
  rw [code,d.1.bit_tape,codeFn]
  split <;> simp

theorem graphAt (a : Inside x₀) (n : N M) : At (code x₀) n (x₀ n) := by
  let h := Computes.self a
  have d : Computes x₀ (codeFn x₀) :=
    (Check.eq (h.ap ident.left) ident.right).choose (kon 1) (kon 0)
  intro k
  rw [code,d.1.bit_tape,codeFn,lo_cp,hi_cp]
  split
  · rename_i e;exact iff_of_true (by simp) e.symm
  rename_i e
  exact iff_of_false (by simpa using (Ne.symm (nz (M:=M)))) (Ne.symm e)

theorem sample_le (g : Arithmetic M) (prime : Fn M) (r : N M) (a : Inside r₀)
    (h : TLe (name g.project r₀) R) :
    TLe (code (negRow g prime r r₀)) R :=
  graphPC (negPC g prime r (Computes.trans h (enter g.projectPC a)))

/-- Arithmetic of the projection on a single plus digit. -/
structure Cyclic (g : Arithmetic M) (prime : Fn M) : Prop where
  limit : ∀ r l x, hi r ≤ 1 → x < g.size (cell r l) → g.project (cp r x) < prime r
  law : ∀ r l x y, hi r ≤ 1 → x < g.size (cell r l) → y < g.size (cell r l) →
    let z := g.mul (cp (cell r l) (cp 1 (cp x y)))
    let t := plus (g.project (cp r y)) (g.project (cp r x))
    t = g.project (cp r z) ∨ t = plus (g.project (cp r z)) (prime r)

theorem ask_le (s : Seed M) (j : N M) : ask s j ≤ 1 := by
  rw [ask,ite_eq_left (lo_le _)]
  rcases bit_cases s.tuple (lo j) with e|e
  · rw [e];exact .inr (next _)
  rw [e];exact refl _

end Product

end Directed
