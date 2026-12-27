import IU13BDyDescent

/-! The fixed all-zero output is only required on eventual inputs belonging to the closed piece. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem zero_extend (e : Expansion L I J F f) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Subspace M I t r) (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (k : Closed M (M.power M.omega) T K) (h : Continuous M (M.power M.omega) T g)
    (zero : ∀ x, M.mem x K → Eventually M M.omega x → M.app g x = M.empty) :
    ∃ v, Continuous M I r v ∧ ∀ x, M.mem x K → M.app v (M.app f x) = M.app f (M.app g x) := by
  obtain ⟨R,_,sp,_⟩ := subspace (M := M) K T
  obtain ⟨G,m,z⟩ := restrict_cont
    (show Cont M (M.power M.omega) T (M.power M.omega) T g from h) k.1 sp
  obtain ⟨H,u',read⟩ := composition m (continuous e top s ct)
  have eq (x y) (hx : M.mem x K) (hy : M.mem y K) (w : M.app f x = M.app f y) :
      M.app H x = M.app H y := by
    rw [read _ hx,read _ hy,z _ hx,z _ hy]
    rcases fibers e (k.1 _ hx) (k.1 _ hy) w with rfl|v'
    · rfl
    · rw [zero _ hx v'.1,zero _ hy v'.2]
  obtain ⟨_,_,_,v,d,_,_,_,_,_,i',v',j'⟩ := descend_extend e top s ct sp k u' eq
  exact ⟨v,v',fun _ hx => by rw [j' _ ((d _).mpr ⟨_,hx,rfl⟩),i' _ hx,read _ hx,z _ hx]⟩

end IU13B.ModelBT.Line.Dyad
