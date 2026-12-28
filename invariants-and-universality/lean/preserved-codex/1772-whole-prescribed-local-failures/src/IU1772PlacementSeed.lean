import IU1772AnchorLink
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def seed (A j K C O F H : ZFSet.{u}) :=
  insert j (insert K (insert C (insert O (insert F (insert H A)))))

theorem seeded : x ∈ seed A j K C O F H ↔
    x = j ∨ x = K ∨ x = C ∨ x = O ∨ x = F ∨ x = H ∨ x ∈ A := by
  simp only [seed,mem_insert_iff]

theorem seed_sub : seed A j K C O F H ⊆ U ↔
    j ∈ U ∧ K ∈ U ∧ C ∈ U ∧ O ∈ U ∧ F ∈ U ∧ H ∈ U ∧ A ⊆ U := by
  constructor
  · intro l
    have r (x) (p : x = j ∨ x = K ∨ x = C ∨ x = O ∨ x = F ∨ x = H ∨ x ∈ A) :=
      l (seeded.mpr p)
    exact ⟨r _ (.inl rfl),r _ (.inr (.inl rfl)),r _ (.inr (.inr (.inl rfl))),
      r _ (.inr (.inr (.inr (.inl rfl)))),r _ (.inr (.inr (.inr (.inr (.inl rfl))))),
      r _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      fun _ p => r _ (.inr (.inr (.inr (.inr (.inr (.inr p))))))⟩
  rintro ⟨j',k,c,o,f,h,a⟩ x p
  rcases seeded.mp p with rfl|rfl|rfl|rfl|rfl|rfl|m
  all_goals first | assumption | exact a m

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def seedTest (ha : Slot ctx a) (hj : Slot ctx j) (hk : Slot ctx k)
    (hc : Slot ctx c) (ho : Slot ctx o) (hf : Slot ctx f) (hh : Slot ctx h)
    (hy : Slot ctx y) :
    Test ctx (fun v => y v = seed (a v) (j v) (k v) (c v) (o v) (f v) (h v)) := by
  have l := (Test.mem hj hy).and ((Test.mem hk hy).and ((Test.mem hc hy).and
    ((Test.mem ho hy).and ((Test.mem hf hy).and ((Test.mem hh hy).and (subTest W ha hy))))))
  have b := Test.every W hy ((Test.eq Slot.new hj.up).or ((Test.eq Slot.new hk.up).or
    ((Test.eq Slot.new hc.up).or ((Test.eq Slot.new ho.up).or ((Test.eq Slot.new hf.up).or
      ((Test.eq Slot.new hh.up).or (Test.mem Slot.new ha.up)))))))
  apply (l.and b).iff_of
  intro v _
  dsimp only
  constructor
  · rintro ⟨p,q⟩
    exact ZFSet.ext fun x => ⟨fun k => seeded.mpr (q x k),fun k => (seed_sub.mpr p) k⟩
  intro e
  rw [e]
  exact ⟨seed_sub.mp (fun _ k => k),fun _ m => seeded.mp m⟩
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
