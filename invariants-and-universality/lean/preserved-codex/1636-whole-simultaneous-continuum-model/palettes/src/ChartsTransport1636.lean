import ChartsDomains1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

variable {g : V.obj}

def Table (M : Sets.{0}) (R S K L F : M.obj) :=
  (∃ B, M.Product R R B ∧ M.Map F B S) ∧
    ∀ Z A f g, Discrete.Sigma M Z A → M.Map f Z R → M.Map g Z R →
      Bits M Z A K (M.app f) → Bits M Z A K (M.app g) →
      Bits M Z A L (fun t => M.productAt F (M.app f t) (M.app g t))

namespace Represents
variable {P' : Presentation V X} {Q' : Presentation V Y}

theorem typed (r : Represents P' R) (a : V.mem x R) : V.mem (P'.read x) X := by
  obtain ⟨x,h,rfl⟩ := (r _).mp a
  rwa [P'.left x h]

theorem inject (r : Represents P' R) (h : V.Map f J X) (j : V.InjOn f J) :
    ∃ g, V.Map g J R ∧ V.InjOn g J ∧ ∀ i, V.mem i J → V.app g i = P'.put (V.ev f i) := by
  obtain ⟨g,m,e⟩ := V.func J R (fun x => P'.put (V.ev f x))
    (P'.encode ((DF.const _ _).ev (DF.input _))) (fun _ i => (r _).mpr ⟨_,ev_mem h i,rfl⟩)
  have c : ∀ i, V.mem i J → V.app g i = P'.put (V.ev f i) :=
    fun _ i => (ev_map m i).symm.trans (e _ i)
  refine ⟨g,m,?_,c⟩
  intro x y a b q
  rw [c _ a,c _ b] at q
  exact ev_inj h j a b (P'.injective (ev_mem h a) (ev_mem h b) q)

theorem transport (r : Represents P' R) (s : Represents Q' S) (d : Binary V δ)
    (u : ∀ x y, V.mem x X → V.mem y X → V.mem (δ x y) Y)
    (v : Measurable P' P' Q' δ) :
    ∃ F, Table V.toSets R S P'.K Q'.K F ∧
      ∀ x y, V.mem x X → V.mem y X →
        V.productAt F (P'.put x) (P'.put y) = Q'.put (δ x y) := by
  let c x := Q'.put (δ (P'.read (π₀ V x)) (P'.read (π₁ V x)))
  obtain ⟨F,k,l⟩ := V.func (cross V R R) S c
    (Q'.encode (d (P'.decode (fieldDF V false (DF.input _))) (P'.decode (fieldDF V true (DF.input _)))))
    (by
      intro t h
      obtain ⟨x,y,a,b,rfl⟩ := (cross_spec V _ _ _).mp h
      simp only [c,π₀_pair,π₁_pair]
      exact (s _).mpr ⟨_,u _ _ (r.typed a) (r.typed b),rfl⟩)
  have p (x y) (a : V.mem x R) (b : V.mem y R) :
      V.productAt F x y = Q'.put (δ (P'.read x) (P'.read y)) := by
    unfold Sets.productAt
    rw [←ev_map k (pair_mem a b),l _ (pair_mem a b)]
    simp only [c,π₀_pair,π₁_pair]
  refine ⟨F,⟨⟨_,cross_spec V _ _,k⟩,?_⟩,?_⟩
  · intro Z A f g a m n b e i h
    have t := Discrete.family a
    have w := v t (lift_map P' t r m b) (lift_map P' t r n e)
    refine (w.2.2 i h).congr ?_
    intro z hz
    dsimp only
    rw [p _ _ (m.2 _ hz).1 (n.2 _ hz).1,ev_map m hz,ev_map n hz]
  intro x y a b
  rw [p _ _ ((r _).mpr ⟨_,a,rfl⟩) ((r _).mpr ⟨_,b,rfl⟩),P'.left _ a,P'.left _ b]
end Represents
end Charts
end Interval
end IU1636.Relative
