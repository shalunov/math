import IU1772CeilingShift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def Tagged (u w z : ZFSet.{u}) := u ∈ z ∧ Sub w z ∧ ∀ y ∈ z, y ∈ w ∨ y = u
def InSide (u a b z : ZFSet.{u}) := z ∈ a ∨ ∃ w ∈ b, Tagged u w z
def Sides (u X a b c : ZFSet.{u}) := ∀ z ∈ X, z ∈ c ↔ InSide u a b z

theorem tag_iff : Tagged u w z ↔ z = insert u w := by
  refine ⟨fun h => ZFSet.ext fun x => ?_,?_⟩
  · rw [mem_insert_iff]
    exact ⟨fun k => (h.2.2 _ k).symm,fun k => k.elim (fun e => e.symm ▸ h.1)
      (fun l => h.2.1 _ l)⟩
  rintro rfl
  exact ⟨mem_insert _ _,fun _ l => mem_insert_of_mem _ l,fun _ k => (mem_insert_iff.mp k).symm⟩

section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d : α → ZFSet.{u}}
variable (W : Space N)
include W

def taggedTest (hu : Slot ctx a) (hw : Slot ctx b) (hz : Slot ctx c) :
    Test ctx (fun v => Tagged (a v) (b v) (c v)) :=
  (Test.mem hu hz).and ((Test.Sub W hw hz).and
    (Test.every W hz ((Test.mem Slot.new hw.up).or (Test.eq Slot.new hu.up))))

def sideTest (hu : Slot ctx a) (ha : Slot ctx b) (hb : Slot ctx c) (hz : Slot ctx d) :
    Test ctx (fun v => InSide (a v) (b v) (c v) (d v)) :=
  (Test.mem hz ha).or (Test.someIn W hb (taggedTest W hu.up Slot.new hz.up))
end

theorem avoid (p : Pow N (dropZero n) Y) (wY : w ∈ Y) : (∅ : ZFSet.{u}) ∉ w :=
  fun l => (mem_sdiff.mp (((p.2 _).mp wY).2 l)).2 (mem_singleton.mpr rfl)

theorem untag (p : Pow N (dropZero n) Y) (aY : a ∈ Y) (bY : b ∈ Y)
    (eq : insert (∅ : ZFSet.{u}) a = insert ∅ b) : a = b := by
  have u {a b : ZFSet.{u}} (e : insert (∅ : ZFSet.{u}) a = insert ∅ b)
      (l : a ∈ Y) : a ⊆ b := by
    intro x h
    have m : x ∈ insert (∅ : ZFSet.{u}) b := e ▸ mem_insert_of_mem _ h
    exact (mem_insert_iff.mp m).resolve_left (fun k => avoid p l (k ▸ h))
  exact ZFSet.ext fun _ => ⟨fun h => u eq aY h,fun h => u eq.symm bY h⟩

theorem sides_read (W : Space N) (xn : Pow N n X) (p : Pow N (dropZero n) Y)
    (zn : (∅ : ZFSet.{u}) ∈ n) (nm : n ∈ N) (aY : a ⊆ Y) (bY : b ⊆ Y)
    (l : Sides ∅ X a b c) (wY : w ∈ Y) :
    (w ∈ c ↔ w ∈ a) ∧ (insert (∅ : ZFSet.{u}) w ∈ c ↔ w ∈ b) := by
  obtain ⟨wm,s⟩ := (p.2 _).mp wY
  have sub : w ⊆ n := fun _ k => (mem_sdiff.mp (s k)).1
  have wx := (xn.2 _).mpr ⟨wm,sub⟩
  have tx := (xn.2 _).mpr ⟨insert_mem W (W.down nm zn) wm,
    fun _ h => (mem_insert_iff.mp h).elim (fun e => e.symm ▸ zn) (fun h => sub h)⟩
  rw [l _ wx,l _ tx]
  refine ⟨⟨fun h => h.elim id ?_,.inl⟩,⟨fun h => h.elim ?_ ?_,
    fun k => .inr ⟨w,k,tag_iff.mpr rfl⟩⟩⟩
  · rintro ⟨_,_,m⟩
    exact (avoid p wY m.1).elim
  · exact fun h => (avoid p (aY h) (mem_insert _ _)).elim
  rintro ⟨u,k,e⟩
  exact (untag p wY (bY k) (tag_iff.mp e)).symm ▸ k

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
