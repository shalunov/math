import PaletteAxes1636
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
namespace Palette
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}
variable {b₁ : V.AtMost G.carrier V.omega} {b₂ : V.AtMost H.carrier V.omega}
variable {space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier}
variable {m' : Matrix I J G H D'} {M' : Matrix (Tag V) (Tag V) G H D'}
open Cyclic
variable {B' : Sparse.Sum G I} {C' : Sparse.Sum H I} 
variable {B₁ : Sparse.Sum G J} {C₁ : Sparse.Sum H J}
variable {B₂ : Sparse.Sum G (Tag V)} {C₂ : Sparse.Sum H (Tag V)}

def Factors (v : Bilinear G H D') {G₁ H₁ : GroupCode V} (w : Bilinear G₁ H₁ D') :=
  ∃ (q : Arrow G G₁) (r : Arrow H H₁), Function.Injective q.val ∧ Function.Injective r.val ∧
    ∀ x y, w.val (q.val x) (r.val y) = v.val x y

def Complete (G H : GroupCode V) {G₁ H₁ : GroupCode V} (w : Bilinear G₁ H₁ D') :=
  ∀ I, V.AtMost I (V.power V.omega) → ∀ (B : Sparse.Sum G I) (C : Sparse.Sum H I)
    (v : Bilinear B.H C.H D'), Factors v w

theorem complete (B₂ : Sparse.Sum G (Tag V)) (C₂ : Sparse.Sum H (Tag V))
    (a : Universal M') (w : Bilinear B₂.H C₂.H D')
    (e : ∀ i, V.mem i (Tag V) → ∀ j, V.mem j (Tag V) → ∀ x y,
      w.val (B₂.atom i x) (C₂.atom j y) = M'.val i j x y) : Complete G H w := by
  intro I b B C v
  obtain ⟨f,m,h,t⟩ := a I b (slice B C v)
  obtain ⟨q,u,k⟩ := relabel B B₂ m h
  obtain ⟨r,z,l⟩ := relabel C C₂ m h
  refine ⟨q,r,u,z,same B C (pull (B':=B) (C':=C) w q r) v ?_⟩
  intro i hi j hj x y
  change w.val (q.val _) (r.val _) = _
  rw [k _ hi,l _ hj,e _ (ev_mem m hi) _ (ev_mem m hj),t _ hi _ hj]
  rfl

theorem host (d : Displays V) (g : Abelian G) (h : Abelian H)
    (p : V.AtMost G.carrier V.omega) (q : V.AtMost H.carrier V.omega)
    (a : Abelian D') (l : Law P₃) :
    ∃ (B : Sparse.Sum G (Tag V)) (C : Sparse.Sum H (Tag V))
      (R : Presentation V B.H.carrier) (S : Presentation V C.H.carrier)
      (w : Bilinear B.H C.H D'), Law R ∧ Law S ∧ w.Borel R S P₃ ∧ Complete G H w := by
  obtain ⟨P⟩ := present p G.unit_mem
  obtain ⟨Q⟩ := present q H.unit_mem
  obtain ⟨M,h₁,h₂⟩ := universal d P Q p q l
  obtain ⟨B,R,_,b,j,_⟩ := standard_sum (Charts.tags V) g (law p P)
  obtain ⟨C,S,_,c,k,_⟩ := standard_sum (Charts.tags V) h (law q Q)
  obtain ⟨w,u,e⟩ := M.interpolate B C b c a l h₁
  exact ⟨B,C,R,S,w,j,k,u,complete B C h₂ w e⟩
end Palette
end Interval
end IU1636.Relative
