import LegalPieces1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

variable {l : Digit.{u} k → S.{u}} {w d : S.{u}}

theorem deletionTag {i j : S.{u}} (u : Deletion V n Θ a i t)
    (v : Deletion V n Θ b j x₀) (e : t.Equiv x₀) : i.Equiv j := by
  obtain ⟨_,_,r,_⟩ := u
  obtain ⟨_,_,s,_⟩ := v
  exact (groundPair_inj (r.symm.trans (e.trans s))).1

theorem retag {i j : S.{u}} (u : Deletion V n Θ a i t) (e : i.Equiv j) :
    Deletion V n Θ a j t := by
  obtain ⟨_,hb,q,cut⟩ := u
  refine ⟨_,hb,q.trans (pairSet_congr e (.refl _)),fun x hx y hy => ?_⟩
  rw [cut _ hx _ hy]
  exact and_congr (not_congr ⟨fun h => h.trans e,fun h => h.trans e.symm⟩) Iff.rfl

theorem digitEq (r : RowFaces V N k Θ F₀ x₀ l) {i j : Digit.{u} k}
    (u : (l i).Equiv (l j)) : i = j :=
  ULift.ext (Fin.ext (tickEq (deletionTag (r i).2 (r j).2 u)))

theorem twoShared (c : Frame V m) (sl : Slice V (N.tick k) Θ S₀ F₀)
    (hx : x₀ ∈ S₀) (ha : a ∈ S₀) (r : RowFaces V N k Θ F₀ x₀ l)
    {i j : Digit.{u} k} (hij : i ≠ j)
    (u : ∃ b ∈ N.tick k, Deletion V (N.tick k) Θ a b (l i))
    (v : ∃ b ∈ N.tick k, Deletion V (N.tick k) Θ a b (l j)) : x₀.Equiv a := by
  have agree (m : Digit.{u} k) (z : ∃ b ∈ N.tick k, Deletion V (N.tick k) Θ a b (l m)) :
      ∀ i ∈ N.tick k, ¬i.Equiv (N.tick m.down.val) → ∀ b ∈ Θ, pairSet i b ∈ x₀ ↔ pairSet i b ∈ a := by
    obtain ⟨_,_,g⟩ := z
    have h := (sl.face _).mp (r m).1
    exact (sameDeletion h h (r m).2
      (retag g (deletionTag g (r m).2 (.refl _)))).mp (.refl _)
  apply samePairs ((sl.site _ (c.down sl.sites hx)).mp hx).1
    ((sl.site _ (c.down sl.sites ha)).mp ha).1
  intro z hz
  by_cases e : z.Equiv (N.tick i.down.val)
  · exact agree j v z hz (fun q => hij (ULift.ext (Fin.ext (tickEq (e.symm.trans q)))))
  exact agree i u z hz e

theorem markedSeparate (c : Frame V m) (sl : Slice V (N.tick k) Θ S₀ F₀)
    (hx : x₀ ∈ S₀) (r : RowFaces V N k Θ F₀ x₀ l) (fn : SetFunction S₀ Rl T)
    (edge : pairSet x₀ y₀ ∈ T) (marked : w ∈ y₀)
    (part : Piece V (N.tick k) Θ S₀ T w d)
    {i j : Digit.{u} k} (hi : l i ∈ d) (hj : l j ∈ d) : i = j := by
  rcases part with single | ⟨a,ha,y,_,u,unmarked,all⟩
  · exact digitEq r (single _ hi _ hj)
  by_contra h
  have eq := twoShared c sl hx ha r h (all _ hi) (all _ hj)
  exact unmarked ((PSet.Mem.congr_right (unique fn ((shift eq).mp edge) u)).mp marked)

end IU1795.Ordinary.Transport
end
