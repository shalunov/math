import IU221Topology
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


def Prescribed (g : Fn M) (v : Real M) (d : N M) (x : Real M) :=
  ∀ i, i < d → bit x (g i) = bit v i

def single (i : N M) := tape (fun j => if i = j then (1 : N M) else 0)
theorem single_bit (i j : N M) : bit (single i) j = if i = j then 1 else 0 := by
  have h : Inside (fun j => if i = j then (1 : N M) else 0) := graph_exists (by jl)
  rw [single,h.bit_tape]
  split <;> simp

theorem single_away {i j : N M} (l : i ≠ j) (x : Real M) :
    bit (addBits x (single i)) j = bit x j :=
  zero_bit (by rw [single_bit,ite_eq_right l])

theorem single_at (i : N M) (x : Real M) :
    bit (addBits x (single i)) i ≠ bit x i := by
  rw [add_bit,single_bit,ite_eq_left rfl]
  rcases bit_cases x i with h|h <;> simp [h,nz,Ne.symm nz]

variable {g₀ : Fn M} {d n : N M}

theorem prescribeD (h : Inside g₀) (v : Real M) (q : Num A i) (r : RV A x) :
    D A (fun t => Prescribed g₀ v (i t) (x t)) := by
  let j := Num.norm (V.last A)
  exact D.allN ((j.lt q.up).imp ((bitD r.up ((FnV.fixed h).call j)).eq
    (bitD (RV.const _) j)))

theorem prescribeR (h : Inside g₀) (v : Real M) (d : N M) :
    Region M (Prescribed g₀ v d) := fun r => prescribeD h v (Num.const _) r

theorem half_step (h : Inside g₀) (v : Real M)
    (inj : ∀ i, i < d → g₀ d ≠ g₀ i) (bound : ∀ i, i < S d → g₀ i < n) :
    size (Prescribed g₀ v d) n =
      plus (size (Prescribed g₀ v (S d)) n) (size (Prescribed g₀ v (S d)) n) := by
  let P := Prescribed g₀ v (S d)
  let a := single (g₀ d)
  let Q := fun x => P (addBits x a)
  have p : Region M P := prescribeR h _ _
  have q : Region M Q := fun t => p (addD t (RV.const _))
  have eq : size Q n = size P n :=
    anti (size_translate_le p n a) (size_translate p n a)
  have l : Local n P := fun _ _ t r i g => (t _ (bound i g)).symm.trans (r i g)
  have dis (x) (u : P x) (w : Q x) : False :=
    single_at _ _ ((w d (next _)).trans (u _ (next _)).symm)
  have iff (x) : Prescribed g₀ v d x ↔ P x ∨ Q x := by
    constructor
    · intro t
      by_cases b : bit x (g₀ d) = bit v d
      · apply Or.inl; intro i hi
        rcases ltS.mp hi with rfl|lt
        · exact b
        exact t i lt
      apply Or.inr; intro i hi
      rcases ltS.mp hi with same|lt
      · subst i
        change bit (addBits x (single (g₀ d))) (g₀ d) = bit v d
        rw [add_bit,single_bit,ite_eq_left rfl]
        rcases bit_cases x (g₀ d) with r|r <;> rcases bit_cases v d with s|s <;>
          simp [r,s,nz,Ne.symm nz] at b ⊢
      exact (single_away (inj i lt) x).trans (t i lt)
    rintro (r|r) i t
    · exact r _ (ltS.mpr (.inr t))
    exact (single_away (inj i t) x).symm.trans (r _ (ltS.mpr (.inr t)))
  exact (size_add p q l dis iff).trans (congrArg (plus (size P n)) eq)

/-- An arbitrary internal finite list of distinct addresses has exactly
the fair mass of its prescribed bit pattern at every sufficient level. -/
theorem pattern_count (h : Inside g₀) (v : Real M) (inj : OneOne g₀ d)
    (bound : ∀ i, i < d → g₀ i < n) :
    stretch (size (Prescribed g₀ v d) n) d = pow n := by
  apply D.ind (r:=fun k => k ≤ d → stretch (size (Prescribed g₀ v k) n) k = pow n)
    _ _ _ d (refl _)
  · let t := Num.norm (V.root M)
    let z := size_param (P:=fun a => Prescribed g₀ v (asN M a)) (Num.const n)
      (prescribeD h v t.up.up (RV.view (V.last _)))
    exact (t.le (Num.const _)).imp ((stretchD z t).eq (Num.const _))
  · intro _
    have u : Prescribed g₀ v 0 = (fun _ => True) :=
      funext fun _ => propext (iff_true_intro (fun i l => (lt0 i l).elim))
    rw [u,stretch_zero,size_all]
  intro k ih e
  have lt := Sle.mp e
  have q := ih (.inr lt)
  rw [half_step (d:=k) (n:=n) h v
    (fun i a b => ne_of_lt a (inj _ _ (trans a lt) lt b.symm))
    (fun i a => bound _ (tll a e)),stretch_add] at q
  rwa [stretch_s]

/-- The induced row product has this law on every internal finite
cylinder. The site list is a pair of internal coordinate sequences. -/
theorem fair_cylinders (h : Numbered M I e) (s t : M.obj) (v : Real M) (d : N M)
    (typed : ∀ i : N M, i < d → M.mem (read M s i.v) I)
    (inj : ∀ i j : N M, i < d → j < d → read M s i.v = read M s j.v →
      val M t i = val M t j → i = j) :
    ∃ k, ∀ n, k ≤ n → stretch (size (fun x => ∀ i : N M, i < d →
      bit (IU222FO.row M (sample I e x) (read M s i.v)) (val M t i) = bit v i) n) d = pow n := by
  let f (i : N M) := cp (serial M e (read M s i.v)) (val M t i)
  have inside : Inside f := graph_exists (by unfold f serial; jl)
  have distinct : OneOne f d := by
    intro i j a b g
    obtain ⟨u,w⟩ := site_inj h (typed i a) (typed j b) g
    exact inj i j a b u w
  obtain ⟨m,hm⟩ := finite_bound inside d
  have eq : (fun x => ∀ i : N M, i < d →
      bit (IU222FO.row M (sample I e x) (read M s i.v)) (val M t i) = bit v i) =
      Prescribed f v d := by
    funext x; apply propext; apply forall_congr'
    intro i
    exact ⟨fun q l => (sample_bit (typed i l) _ _ _).symm.trans (q l),
      fun q l => (sample_bit (typed i l) _ _ _).trans (q l)⟩
  rw [eq]
  exact ⟨S m,fun _ l => pattern_count inside v distinct (fun i a => tll (llt (hm i a) (next _)) l)⟩

end IU221FO
