import CanonicalCut1795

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

variable {a b n i t t' f g : S.{u}}

theorem samePairs
    (ha : ∀ z ∈ a, ∃ j ∈ n, ∃ y ∈ Θ, z.Equiv (pairSet j y))
    (hb : ∀ z ∈ b, ∃ j ∈ n, ∃ y ∈ Θ, z.Equiv (pairSet j y))
    (p : ∀ j ∈ n, ∀ y ∈ Θ, pairSet j y ∈ a ↔ pairSet j y ∈ b) : a.Equiv b := by
  apply PSet.Mem.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,hj,_,hy,e⟩ := ha _ hz
    exact (PSet.Mem.congr_left e).mpr ((p _ hj _ hy).mp ((PSet.Mem.congr_left e).mp hz))
  intro hz
  obtain ⟨_,hj,_,hy,e⟩ := hb _ hz
  exact (PSet.Mem.congr_left e).mpr ((p _ hj _ hy).mpr ((PSet.Mem.congr_left e).mp hz))

theorem sameDeletion (ht : FaceAt V Θ n t) (ht' : FaceAt V Θ n t')
    (d : Deletion V n Θ a i t) (d' : Deletion V n Θ b i t') :
    t.Equiv t' ↔ ∀ j ∈ n, ¬j.Equiv i → ∀ y ∈ Θ, pairSet j y ∈ a ↔ pairSet j y ∈ b := by
  obtain ⟨f,_,u,r⟩ := d
  obtain ⟨g,_,w,s⟩ := d'
  constructor
  · intro e j hj h y hy
    have eq := (groundPair_inj (u.symm.trans (e.trans w))).2
    have v := @PSet.Mem.congr_right _ _ eq (w := pairSet j y)
    rwa [r _ hj _ hy,s _ hj _ hy,and_iff_right h,and_iff_right h] at v
  intro e
  refine u.trans ((pairSet_congr (.refl i) ?_).trans w.symm)
  refine samePairs (cutTyped ht u) (cutTyped ht' w) (fun j hj y hy => ?_)
  rw [r _ hj _ hy,s _ hj _ hy]
  exact and_congr_right (fun h => e _ hj h _ hy)

variable {I : Type u} {k : ℕ} {p : Fin k ≃ I}
def pos (N : Clock O) (p : Fin k ≃ I) (i : I) := N.tick (p.symm i).val

theorem posIn (p : Fin k ≃ I) (e : n.Equiv (N.tick k)) (i : I) : pos N p i ∈ n :=
  (PSet.Mem.congr_right e).mpr ((N.lt _ _).mpr (p.symm i).isLt)

theorem posEq {i j : I} (e : (pos N p i).Equiv (pos N p j)) : i = j :=
  p.symm.injective (Fin.ext (tickEq e))

theorem posEnum (down : ∀ n ∈ O, Normalize.sub n O) (e : n.Equiv (N.tick k))
    (p : Fin k ≃ I) (hi : i ∈ n) : ∃ l, i.Equiv (pos N p l) := by
  obtain ⟨j,u⟩ := (ticks down e).mp hi
  exact ⟨p j,by simpa only [pos,Equiv.symm_apply_apply]⟩

theorem shift {j y : S.{u}} (e : i.Equiv j) :
    pairSet i y ∈ f ↔ pairSet j y ∈ f := PSet.Mem.congr_left (pairSet_congr e (.refl _))

theorem atValues {x y : S.{u}} (fn : SetFunction n Θ a) (gn : SetFunction n Θ b)
    (u : pairSet i x ∈ a) (w : pairSet i y ∈ b) :
    (∀ z ∈ Θ, pairSet i z ∈ a ↔ pairSet i z ∈ b) ↔ x.Equiv y := by
  refine ⟨fun h => unique gn ((h x (typed fn u).2).mp u) w,fun h z _ => ?_⟩
  exact ⟨fun r => (PSet.Mem.congr_left (pairSet_congr (.refl i)
    ((unique fn r u).trans h))).mpr w,fun r => (PSet.Mem.congr_left (pairSet_congr (.refl i)
    ((unique gn r w).trans h.symm))).mpr u⟩

end IU1795.Ordinary.Transport
end
