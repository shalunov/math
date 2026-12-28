import IU13BTowerProject

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}


/-- The tower is an internal relation on the subsets of the index set
and the subsets of the set of possible partial label graphs. -/
def Codes (M : ZFCModel.{0}) (F κ μ f W : M.obj) :=
  ∃ P, M.Product F κ P ∧ M.Rel (M.power F) (M.power (M.power P)) W (At M κ μ · f ·)

theorem codes (M : ZFCModel.{0}) (F κ μ f : M.obj) : ∃ W, Codes M F κ μ f W := by
  obtain ⟨P,p⟩ := M.cartesian F κ
  obtain ⟨W,y⟩ := M.relate (M.power F) (M.power (M.power P)) (push κ (push μ (M.env f)))
    (fun e => At M (e 2) (e 3) (e 0) (e 4) (e 1))
    (by unfold At Big Rising Change; sets16410)
  exact ⟨W,P,p,y⟩

theorem Codes.decode (c : Codes M F κ μ f W) (s : M.sub A F)
    (b : ∀ y, M.mem y R → M.Map y A κ) :
    M.atPair W A R ↔ At M κ μ A f R := by
  obtain ⟨P,p,r⟩ := c
  refine r.2 _ _ ((M.laws.power_spec _ _).mpr s) ((M.laws.power_spec _ _).mpr ?_)
  intro y hy
  apply (M.laws.power_spec _ _).mpr
  intro v hv
  obtain ⟨i,a,rfl⟩ := (b _ hy).1 _ hv
  exact (p _).mpr ⟨_,_,s _ a,((b _ hy).2 _ a).1,rfl⟩

theorem restrict_unique (e : M.Map f F κ) (l : M.Map g A κ) (s : M.sub g f)
    (m : M.Map h A κ) (v : M.sub h f) : g = h := by
  exact Wadge.map_eq l m fun i b =>
    (map_at e (s _ (l.2 i b).2)).symm.trans (map_at e (v _ (m.2 i b).2))

theorem at_iff (e : M.Map f F κ) (m : M.Map h A κ) (v : M.sub h f) :
    At M κ μ A f R ↔ Big M κ μ A h R := by
  constructor
  · rintro ⟨g,l,s,d₀⟩
    exact restrict_unique e l s m v ▸ d₀
  exact fun k₀ => ⟨_,m,v,k₀⟩

end IU13B1.Towers
