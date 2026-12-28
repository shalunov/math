import FoldTensor1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}
variable {N' : Sparse.Sum H I} {W' : Presentation V N'.H.carrier} {T' : Presentation V H.carrier}
variable {φ ψ' : V.obj → Point G → Point H}
variable {M' : Sparse.Sum H J} {L' : Presentation V J} {S' : Presentation V M'.H.carrier}
variable {U' : Presentation V D'.carrier}
variable {F' : Sparse.Sum D' I} {E' : Sparse.Sum D' J}
variable {O' : Operator F'} {P₁ : Operator E'}
variable {w' : V.obj → Point M'.H}

namespace Matrix
variable (m' : Matrix I J G H D') (B' : Sparse.Sum G I) (M' : Sparse.Sum H J)
    (O' : Operator F') (P₁ : Operator E')

variable {R' : Presentation V B'.H.carrier} {S' : Presentation V M'.H.carrier}
    {Y' : Presentation V F'.H.carrier} {Z' : Presentation V E'.H.carrier}

theorem borel (b : Layout Q' P'' G.id R') (c : Layout L' T' H.id S')
    (s : Layout Q' U' D'.id Y') (r : Layout L' U' D'.id Z')
    (k : Law U') (h : m'.Borel Q' L' P'' T' U') :
    (m'.tensor B' M' O' P₁).Borel R' S' U' := by
  intro Z A x y a u v
  apply evaluate O' (Φ:=fun t => m'.column M' P₁ (y t)) a b s k u
    (fun t i z => m'.lineD _ _ i z (v.dg t)) (fun _ _ => m'.column_linear _ _ _)
  intro i g p q
  apply evaluate P₁ (Φ:=fun t => m'.along (i t) (g t)) a c r k v
    (fun t j z => m'.df (p.1 t) j (q.dg t) z) (fun _ e => m'.linear (p.2.1 _ e) _)
  exact fun j w => h a p j q w

theorem interpolate (b : Layout Q' P'' G.id R') (c : Layout L' T' H.id S')
    (d : Abelian D') (k : Law U') (h : m'.Borel Q' L' P'' T' U') :
    ∃ w : Bilinear B'.H M'.H D', w.Borel R' S' U' ∧
      ∀ i, V.mem i I → ∀ j, V.mem j J → ∀ x y,
        w.val (B'.atom i x) (M'.atom j y) = m'.val i j x y := by
  obtain ⟨F⟩ := direct_sum d I
  obtain ⟨E⟩ := direct_sum d J
  obtain ⟨l₁⟩ := operator F d
  obtain ⟨l₂⟩ := operator E d
  obtain ⟨Y,s⟩ := layout Q' U' D'.unit_mem F.carrier
  obtain ⟨Z,r⟩ := layout L' U' D'.unit_mem E.carrier
  exact ⟨_,m'.borel B' M' l₁ l₂ b c s r k h,fun _ a _ v => m'.entry _ _ _ _ a v⟩
end Matrix
end Fold
end Interval
end IU1636.Relative
