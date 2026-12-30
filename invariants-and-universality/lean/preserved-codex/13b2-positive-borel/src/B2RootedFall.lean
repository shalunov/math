import B2UpperInputs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}

/-- The input graph need not be a tree, or countable. Membership in
    the ranked part is forward closed under the original graph edges. -/
theorem rooted_fall (d : Assembly V H T E A R f) (h : Branch N₀ (ι.j T) (ι.j E) s₀)
    (r : N₀.mem (N₀.app s₀ N₀.empty) (ι.j A)) : False := by
  have next (x y) (m : N₀.mem x (ι.j A)) (c : N₀.mem y (ι.j T))
      (e : N₀.atPair (ι.j E) x y) : N₀.mem y (ι.j A) := by
    obtain ⟨x,mx,rfl⟩ := (ι.members _ _).mp m
    obtain ⟨y,cy,rfl⟩ := (ι.members _ _).mp c
    obtain ⟨_,k⟩ := (d.segment _ _ ((d.domain _).mp mx).1 (d.graph.2 _ mx).2).1
      _ cy ((ι.graph _ _ _).mp e)
    exact (ι.mem _ _).mpr (pair_domain d.graph k).1
  have all : ∀ n, N₀.mem n N₀.omega → ∃ x, N₀.atPair s₀ n x ∧ N₀.mem x (ι.j A) := by
    refine N₀.induct (push s₀ (N₀.env (ι.j A)))
      (fun a => ∃ x, N₀.atPair (a 1) (a 0) x ∧ N₀.mem x (a 2)) (by sets16410)
      ⟨_,(h.1.2 _ N₀.laws.infinity.1.1).2,r⟩ ?_
    rintro n m ⟨x,z,k⟩
    obtain ⟨p,q⟩ := h.1.2 _ (N₀.laws.infinity.1.2 _ m)
    exact ⟨_,q,next _ _ ((map_at h.1 z).symm ▸ k) p (h.2 _ m)⟩
  have b : Branch N₀ (ι.j A) (ι.j E) s₀ := by
    refine ⟨⟨h.1.1,?_⟩,h.2⟩
    intro n m
    obtain ⟨x,z,k⟩ := all _ m
    rw [map_at h.1 z]
    exact ⟨k,z⟩
  refine excludes (R := ι.j R) (f := ι.j f) ?_ b
  refine ⟨lift_map ι d.graph,?_⟩
  intro x y u v j
  obtain ⟨x,ux,rfl⟩ := (ι.members _ _).mp u
  obtain ⟨y,vy,rfl⟩ := (ι.members _ _).mp v
  rw [lift_app ι d.graph ux,lift_app ι d.graph vy,ι.mem]
  exact ((d.segment _ _ ((d.domain _).mp ux).1 (d.graph.2 _ ux).2).2 _).mpr
    ⟨_,((d.domain _).mp vy).1,(ι.graph _ _ _).mp j,(d.graph.2 _ vy).2⟩

end IU13B2.Dyadic.InternalTree.Loom
