import TraceReadback1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {n ord arg old : S.{u}} {k : ℕ}

/-- Recover the order, even when the internal bijection is supplied first.
The external equivalence only describes the edges already in ord. -/
theorem readOrder (down : ∀ n ∈ O, Normalize.sub n O) (d : DomainsIn V θ v)
    (e : n.Equiv (N.tick k)) (hg : ord ∈ V) (g : OrderGraph n (axisSet M I) ord) :
    ∃ p : Fin k ≃ I, Positions V N n (axisSet M I) ord (orderKeys M p) := by
  have hi (i : Fin k) : N.tick i.val ∈ n := (ticks down e).mpr ⟨i,.refl _⟩
  have existsKey (i : Fin k) : ∃ l : I, pairSet (N.tick i.val) (key M l) ∈ ord := by
    obtain ⟨z,hz,h⟩ := (g.1.1.2 _ (hi i)).1
    obtain ⟨l,u⟩ := (d.exact.positions _).mp hz
    exact ⟨l,(PSet.Mem.congr_left (pairSet_congr (.refl _) u)).mp h⟩
  choose f edge using existsKey
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have a := edge i
      rw [eq] at a
      exact Fin.ext (tickEq (g.1.2 _ (d.pos _) _ (hi i) _ (hi j) a (edge j)))
    intro l
    obtain ⟨z,hz,h⟩ := g.2 _ (d.pos l)
    obtain ⟨i,u⟩ := (ticks down e).mp hz
    exact ⟨i,d.distinct _ _ (unique g.1.1 (edge i)
      ((PSet.Mem.congr_left (pairSet_congr u (.refl _))).mp h))⟩
  let p := Equiv.ofBijective f bij
  refine ⟨p,by rw [(keyOrder p d).1]; exact e,hg,g,?_⟩
  intro i h
  unfold orderKeys at h ⊢
  rw [List.getElem_ofFn]
  exact edge ⟨i,by simpa using h⟩

omit [Nontrivial I] in
theorem Positions.atKey {p : Fin k ≃ I}
    (q : Positions V N n (axisSet M I) ord (orderKeys M p)) (i : Fin k) :
    pairSet (N.tick i.val) (key M (p i)) ∈ ord := by
  have h := q.reads i.val (by simpa only [orderKeys,List.length_ofFn] using i.isLt)
  simp only [orderKeys,List.getElem_ofFn] at h
  exact h

omit [Nontrivial I] in
theorem labelAtKey {p : Fin k ≃ I} (q : Positions V N n (axisSet M I) ord (orderKeys M p))
    (u : SetFunction (axisSet M I) K old) (w : SetFunction n K arg)
    (g : Reindexed n (axisSet M I) K ord old arg) (i : Fin k) (b : S.{u}) :
    pairSet (key M (p i)) b ∈ old ↔ pairSet (N.tick i.val) b ∈ arg :=
  application q.order u w g (q.atKey i)

theorem zeroOrder (c : Frame V m) (ho : O ∈ V) (N : Clock O)
    (down : ∀ n ∈ O, Normalize.sub n O) :
    ∃ ord, Positions V N (N.tick 0) (N.tick 0) ord [] := by
  apply makePositions (N := N) (keys := []) c ho down (c.down ho (N.mem 0)) (.refl _)
  · intro z
    rw [ticks down (N := N) (.refl (N.tick 0))]
    simp
  exact fun i => Fin.elim0 i

end IU1795.Ordinary.Canonical
end
