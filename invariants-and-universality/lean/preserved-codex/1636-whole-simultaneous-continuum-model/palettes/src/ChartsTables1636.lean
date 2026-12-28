import ChartsTransport1636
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

/-- All nonempty standard Borel palettes are available to the same
standard Borel domain. The row and column tags coincide and are injective. -/
def Palettes (M : Sets.{0}) :=
  ∃ R L, Standard M R L ∧ ∀ X K, Standard M X K → (∃ x, M.mem x X) →
    ∃ F, Table M R X L K F ∧
      ∀ J, M.AtMost J (M.power M.omega) → ∀ H, (∃ W, M.Product J J W ∧ M.Map H W X) →
        ∃ r, M.Map r J R ∧ M.InjOn r J ∧
          ∀ i j, M.mem i J → M.mem j J →
            M.productAt F (M.app r i) (M.app r j) = M.productAt H i j

theorem palettes (d : Displays V) : Palettes V.toSets := by
  obtain ⟨R,g,u⟩ := (tags V).range
  have t : Represents (tags V) R := u
  refine ⟨_,_,g,?_⟩
  rintro X K s ⟨x,e⟩
  let P' := fromStandard s e
  have v : Represents P' X := fun _ => ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨_,h,rfl⟩;exact h⟩
  obtain ⟨δ,p⟩ := decoder d P'
  obtain ⟨F,h,w⟩ := t.transport v p.df p.typed p.measurable
  refine ⟨F,h,?_⟩
  rintro J a H ⟨W,b,m⟩
  obtain ⟨f,k,i,y⟩ := p.read _ a (fun x y => V.ev H (V.ordered x y))
    (fun i j => (DF.const _ H).ev (i.ordered j)) (fun _ _ u v => ev_mem m (pair_of b u v))
  obtain ⟨r,n,c,l⟩ := t.inject k i
  refine ⟨r,n,c,?_⟩
  intro i j u v
  rw [l _ u,l _ v,w _ _ (ev_mem k u) (ev_mem k v),y _ _ u v,ev_map m (pair_of b u v)]
  rfl
end Charts
end Interval
end IU1636.Relative
