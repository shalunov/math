import GH.Base

namespace GH
variable {X : Type*} (G : SimpleGraph X) (r : ℕ) (Z : Set X) (U : ℕ → Set X)

def Hits (v : X) (i : ℕ) := ∃ w ∈ Z, Near G r v w ∧ w ∈ U i
def Inside (v : X) (i : ℕ) := ∀ w ∈ Z, Near G r v w → w ∈ U i
def Divides (v : X) (i : ℕ) := Hits G r Z U v i ∧ ¬ Inside G r Z U v i
def Split (v : X) := ∃ i, Divides G r Z U v i
def Sep := ∀ ⦃i j : ℕ⦄, i < j → ∀ ⦃v⦄, v ∈ U i →
  (∀ w, Near G (4*r) v w → w ∈ U j) ∨ (∀ w, Near G (4*r) v w → w ∉ U j)

def Mark (c : Prop) (v : X) (i : ℕ) :=
  (c → Divides G r Z U v i) ∧ (¬c → IsLeast {j | Inside G r Z U v j} i)

variable {G r Z U} {v w : X} {i j : ℕ} {c : Prop}

lemma mark_exists (cov : ∀ v ∈ Z, ∃ i, Inside G r Z U v i)
    (hv : v ∈ Z ∧ (Split G r Z U v ↔ c)) : ∃ i, Mark G r Z U c v i := by
  classical
  by_cases h : c
  · obtain ⟨i, hi⟩ := hv.2.mpr h
    exact ⟨i, fun _ => hi, fun hn => (hn h).elim⟩
  · have e := cov v hv.1
    exact ⟨Nat.find e, fun hc => (h hc).elim, fun _ =>
      ⟨Nat.find_spec e, fun _ hj => Nat.find_min' e hj⟩⟩

lemma Mark.hits (hi : Mark G r Z U c v i) (hv : v ∈ Z) : Hits G r Z U v i := by
  by_cases h : c
  · exact (hi.1 h).1
  · exact ⟨v, hv, near_self G r v, (hi.2 h).1 v hv (near_self G r v)⟩

lemma mark_le (sep : Sep G r U) (hv : v ∈ Z ∧ (Split G r Z U v ↔ c))
    (d : Near G r v w) (hi : Mark G r Z U c v i) (hj : Mark G r Z U c w j) :
    i ≤ j := by
  by_cases h : c
  · by_contra! lt
    obtain ⟨u, _, du, hu⟩ := (hj.1 h).1
    have close : ∀ z, Near G r v z → Near G (4*r) u z :=
      fun _ dz => near_mono (near_add (near_symm du) (near_add (near_symm d) dz)) (by omega)
    rcases sep lt hu with yes | no
    · exact (hi.1 h).2 fun z _ dz => yes z (close z dz)
    · obtain ⟨z, _, dz, hz⟩ := (hi.1 h).1
      exact no z (close z dz) hz
  · apply (hi.2 h).2
    by_contra hn
    exact h (hv.2.mp ⟨j, ⟨v, hv.1, near_self G r v, (hj.2 h).1 v hv.1 (near_symm d)⟩, hn⟩)

lemma mark_eq (sep : Sep G r U) (hv : v ∈ Z ∧ (Split G r Z U v ↔ c))
    (hw : w ∈ Z ∧ (Split G r Z U w ↔ c)) (d : Near G r v w)
    (hi : Mark G r Z U c v i) (hj : Mark G r Z U c w j) : i = j :=
  le_antisymm (mark_le sep hv d hi hj) (mark_le sep hw (near_symm d) hj hi)

variable (G r Z U)

theorem colors_fin [G.LocallyFinite] (sep : Sep G r U) (cov : ∀ v ∈ Z, ∃ i, Inside G r Z U v i)
    (bd : ∀ i, ∃ b, Bound G (4*r) (U i) b) (c : Prop) (v : X) :
    {w | F G r {z | z ∈ Z ∧ (Split G r Z U z ↔ c)} v w}.Finite := by
  let C := {z | z ∈ Z ∧ (Split G r Z U z ↔ c)}
  by_cases hv : v ∈ C
  · obtain ⟨i, hi⟩ := mark_exists cov hv
    obtain ⟨u, _, du, hu⟩ := hi.hits hv.1
    obtain ⟨b, hb⟩ := bd i
    have project {w} (p : F G r C v w) : Mark G r Z U c w i ∧
        ∃ y, Near G r w y ∧ F G (3*r) (U i) u y := by
      induction p with
      | start => exact ⟨hi, u, du, .start hu⟩
      | step p d hw ih =>
        obtain ⟨j, hj⟩ := mark_exists cov hw
        obtain rfl := mark_eq sep p.right hw d ih.1 hj
        obtain ⟨y, dy, q⟩ := ih.2
        obtain ⟨z, _, dz, hz⟩ := hj.hits hw.1
        exact ⟨hj, z, dz, .step q (near_mono (near_add (near_symm dy) (near_add d dz))
          (by omega)) hz⟩
    apply (ball_fin G (b+r) u).subset
    intro w p
    obtain ⟨y, dy, q⟩ := (project p).2
    exact near_add (hb (q.mono (Set.Subset.refl _) (by omega))) (near_symm dy)
  · exact Set.finite_empty.subset fun _ p => (hv (F.left p)).elim

end GH
