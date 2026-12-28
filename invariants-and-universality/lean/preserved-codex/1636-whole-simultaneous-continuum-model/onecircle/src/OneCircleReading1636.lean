import OneCircleSum1636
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
namespace OneCircle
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
variable {L : Dual G H}
variable {B : Sparse.Sum G I} {F₁ : Sparse.Sum D I} {E : Entries G D}
  {Y₁ : Dual G B.H} {O₁ : Fold.Operator F₁}
variable {P₀ : Presentation V I} {Q₀ : Presentation V B.H.carrier}
  {R₀ : Presentation V F₁.H.carrier} {U₀ : Presentation V Y₁.H.carrier}

variable (E : Entries G D) (B : Sparse.Sum G (Tag V)) {F : Sparse.Sum D (Tag V)}
  (O : Fold.Operator F) (Y : Dual G B.H)

theorem borel {Q : Presentation V B.H.carrier} {R : Presentation V F.H.carrier}
    {U : Presentation V Y.H.carrier}
    (b : Layout (Charts.tags V) P₁ G.id Q) (c : Layout (Charts.tags V) p' D.id R)
    (k : Law p') (h : E.Borel P₁ p') (y : Y.eval.Borel U P₁ Q) :
    (tensor E B O Y).Borel Q U p' := by
  intro Z A x z a u v
  apply evaluate O (Φ:=fun t => along E B O Y (z t)) a b c k u
    (fun t i w => valueD _ _ _ i (Y.eval.df (v.dg t) w))
    (fun _ _ => along_linear _ _ _ _ _)
  intro i g p q
  apply evaluate O (Φ:=fun t => E.val (i t)) a b c k (y a v q)
    (fun t j w => E.df (p.1 t) j w) (fun _ _ => linear _ _)
  exact fun j w => h a p j w

variable {N : Sparse.Sum G J} {φ : V.obj → Point N.H → Point D}
theorem coefficients (N : Sparse.Sum G J) {φ : V.obj → Point N.H → Point D}
    (d : Coefficients φ) (p : Preserves J φ) :
    ∃ m : Entries G D, ∀ i, V.mem i J → ∀ j x, m.val i j x = φ i (N.atom j x) := by
  let u (i j : V.obj) (x) := if V.mem i J then φ i (N.atom j x) else 1
  refine ⟨⟨u,?_,?_⟩,?_⟩
  · intro _ _ _ _ _ i j x
    exact Profiles.branchDG (DP.mem i.up (DF.const _ _)) (d i (N.atomD j x)) (DG.const _ _)
  · intro i j x y
    unfold u
    split
    · rename_i h
      rw [N.atom_mul,p _ h]
    rw [one_mul]
  intro i b j x
  exact ite_eq_left b

theorem read_rows (r : E.Universal) (l : V.AtMost J (V.power V.omega))
    (d : Coefficients φ) (p : Preserves J φ) :
    ∃ f, V.Map f J (Tag V) ∧ V.InjOn f J ∧ ∃ s : Arrow N.H B.H,
      Function.Injective s.val ∧ (∀ i, V.mem i J → ∀ x, s.val (N.atom i x) = B.atom (V.ev f i) x) ∧
      ∀ i, V.mem i J → ∀ z, (row E B O (V.ev f i)).val (s.val z) = φ i z := by
  obtain ⟨m,u⟩ := coefficients N d p
  obtain ⟨f,a,h,k⟩ := r J l m
  obtain ⟨s,b,e⟩ := Palette.relabel N B a h
  refine ⟨_,a,h,s,b,e,?_⟩
  intro i v
  let q : Arrow N.H D := ⟨φ i,fun x => d (DF.const _ _) x,p i v⟩
  refine Fold.unique (B':=N) (q:=Summands.compose s (row E B O (V.ev f i))) (r:=q) ?_
  intro j t x
  change (row E B O _).val (s.val _) = φ i _
  rw [e _ t,at_row _ _ _ (ev_mem a t),k _ v _ t,u _ v]
end OneCircle
end Interval
end IU1636.Relative
