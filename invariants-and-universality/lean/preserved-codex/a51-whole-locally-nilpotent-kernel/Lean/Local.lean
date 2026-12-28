module

public import Follow

/-!
Pull the lattice construction back to the patch. The sparse set used
in the second part is allowed to depend on the starting point of the
residual chain. All points on that chain lie in this same sparse set.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {d s t h L q : ℕ} {m : Scheme G d} {ν : Scheme G h}
  {f : Vec h → Vec d} {S B U D : Set G} {o : X}

theorem useLayers (hd : Test D)
    (a : X → Vec d) (F : X → Set (Vec d))
    (move : ∀ x ∈ Patch B o, ∀ y ∈ Patch B o, Step (D^11) x y → Near 1 (a x) (a y))
    (trace : ∀ x y, Chain (Guide S D) (Patch B o) x y → a y ∈ F x)
    (back : ∀ x ∈ Patch B o, ∀ y ∈ Patch B o, Near L (a x) (a y) → Step U x y)
    (W : Fin q → Set (Vec d))
    (cuts : ∀ i ∈ Patch B o, ∀ j y, Chain (Near 1) (W j) (a i) y → Near L (a i) y)
    (rest : ∀ i ∈ Patch B o, ∀ y, Chain (Near 1) {x | x ∈ F i ∧ ∀ j, x ∉ W j} (a i) y →
      Near L (a i) y) : Local S D U B o q := by
  let V := fun j => a ⁻¹' W j
  refine ⟨V,fun j {x y} p => ?_,fun {x y} p => ?_⟩
  · exact back x p.left.1 y p.right.1 (cuts _ p.left.1 _ _
      ((reach_chain p).map a (fun _ z => z.2)
        (fun x hx y hy e => move _ hx.1 _ hy.1 e)))
  let Y := remaining (Patch B o) V
  let Z := {z | Chain (Guide S D) Y x z}
  have p' : Chain (Guide S D) Z x y := p.restrict (fun _ z => z)
  have inc : Y ⊆ Patch B o := fun _ u => u.1
  have sub : Z ⊆ Patch B o := fun _ u => inc (Chain.right u)
  have h := (remaining_iff.mp p.left).1
  apply back _ h _ (inc p.right)
  apply rest _ h
  refine p'.map a ?_ (fun _ hx _ hy e => move _ (sub hx) _ (sub hy) (smallerStep hd e.1 (by decide)))
  intro z hz
  have a' : Chain (Guide S D) Y x z := hz
  exact ⟨trace x z (a'.mono inc (fun _ _ _ _ e => e)),(remaining_iff.mp a'.right).2⟩

theorem Scheme.localBound (m : Scheme G d) (ν : Scheme G h) (X : Type*) [MulAction G X]
    (p : Regular (axes h) f) (eq : ∀ z, m.eval (f z) = ν.eval z) :
    ∃ l H : ℕ, ∀ P : ℕ, ∃ s₀ : ℕ, ∀ {s t A R}, Window s t A R → s₀ ≤ s → t ≤ s^P →
      ∀ {S : Set G}, Test S → S ⊆ ball ν s →
      ∀ U : Width d, scale A l ≤ U →
      ∀ b ≥ t^H, ∀ o ∈ (good m s b : Set X),
        Local S (rect m A) (rect m U) (rect m R) o (3*h+1) := by
  obtain ⟨c,cnt⟩ := traceCount m p
  obtain ⟨k,_,cmp⟩ := m.compare X
  obtain ⟨e,pe,rep⟩ := m.reps X
  obtain ⟨n,u,eu,mot⟩ := m.motion X e k
  obtain ⟨l,back⟩ := m.returnStep X e n c
  obtain ⟨j,follow⟩ := m.follow ν X p eq e
  obtain ⟨a,box⟩ := m.patchRate X
  let J := max u j
  have uj : u ≤ J := le_max_left _ _
  have jj : j ≤ J := le_max_right _ _
  refine ⟨l,J*k,fun P => ?_⟩
  let M := P*a
  refine ⟨max ((5*(M+1))^(3*h) * (7^d)^(3*h+1)) (5*(M+1)),?_⟩
  intro s t A R v large lim S hs sb U su b hb o ho
  have big := self_power v.top (pe.trans_le (eu.trans uj))
  rw [pow_mul] at hb
  obtain ⟨r,z⟩ := cmp o s (t^J) (v.top.trans big) (v.le.trans big)
    (fun _ q => ho _ (q.weaken hb))
  obtain ⟨g,pr⟩ := rep v z
  let w := scale A n
  let cells (x : X) := site w (g x)
  let F (x : X) := {y | Trace m f r (g x) w y}
  have e₁ := mot v z (power_up v.top uj) pr
  have e₂ := back v pr U su
  have pc := (box v o).1
  have size : AtMost (Patch (rect m R) o) (s^M) := by
    unfold M
    rw [pow_mul]
    exact ⟨pc.1,pc.2.trans (Nat.pow_le_pow_left lim a)⟩
  obtain ⟨large₁,large₂⟩ := max_le_iff.mp large
  obtain ⟨W,cuts,rest⟩ := layers v.two large₁ large₂ _ size cells F
    (fun x _ => cnt s v.two r z.starts z.short w (v.positive n) (g x))
  refine useLayers (rectTest m A) cells F ?_ ?_ e₂ W cuts rest
  · intro x hx y hy h
    exact e₁ x hx (g y) ((pr.size y hy).mono (power_up v.top (eu.trans uj))) (pr.red y hy)
      (by rwa [pr.val y hy])
  intro x y path
  obtain ⟨i,small,hit⟩ := follow v hs sb z pr x y path
  refine ⟨i,(e₁ y path.right _ (small.mono (power_up v.top jj)) (reduced m z.starts _) ?_).symm⟩
  rw [hit]
  exact ((rectTest m A).pow _).refl _

end Weiss.Box
