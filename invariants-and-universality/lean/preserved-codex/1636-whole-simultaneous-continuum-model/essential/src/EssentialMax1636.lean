import RationalRelative1636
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
namespace Essential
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

def EssentialAt (G : GroupCode V) (I : V.obj) :=
  ∀ x : Point G, Tor x → x ≠ 1 → ∃ n : V.N,
    Hull (part G I) (power x n) ∧ power x n ≠ 1

theorem additional (g : Abelian G) (b : Independent (part G I)) (p : Tor x')
    (e : ∀ n, Hull (part G I) (power x' n) → power x' n = 1) :
    Independent (Insert (part G I) x') := by
  obtain ⟨T⟩ := circle V
  obtain ⟨n,t,h⟩ := p
  have a := hull_group (Cyclic.partD G I)
  obtain ⟨d,r⟩ := a.period x'
  have z := (r.bound t (by rw [h];exact a.one)).1
  obtain ⟨q,k,u⟩ := character g T a r z
  have l : Separates (fun y => y = 1) (Hull (part G I)) x' q := by
    refine ⟨k,?_,?_⟩
    · intro i c
      rw [u] at c
      obtain ⟨j,rfl⟩ := (T.exact_order _ z).mult z c
      rw [Exponents.mul,e _ r.1,Exponents.unit]
    rintro y rfl
    exact ⟨0,by rw [q.one,start]⟩
  exact l.independent g (Cyclic.partD _ _) b t h

theorem maximal (g : Abelian G) : ∃ I, V.sub I G.carrier ∧
    Included (part G I) Tor ∧ Independent (part G I) ∧ EssentialAt G I := by
  obtain ⟨X,b,k⟩ := Definable.code (tor g).1
  obtain ⟨I,u,f,w⟩ := internal_maximal (P:=fun i => Independent (part G i)) X
    (independentDP G (DF.input V)) (by_empty (whole G)).1
    (fun _ h v => independent_union h (fun i t => (v i t).2))
  have j : V.sub I G.carrier := fun _ t => b _ (u _ t)
  have l : Included (part G I) Tor := by rw [k];exact fun _ t => u _ t
  refine ⟨I,j,l,f,?_⟩
  intro x h e
  by_contra v
  have a (n : V.N) (y : Hull (part G I) (power x n)) : power x n = 1 :=
    Classical.byContradiction fun z => v ⟨n,y,z⟩
  obtain ⟨J,r,o⟩ := Definable.code (B':=Insert (part G I) x) (insertD (Cyclic.partD G I) x)
  have s := additional g f h a
  rw [o] at s
  have i : Included (part G I) (part G J) := by rw [←o];exact fun _ t => .inl t
  have m : Included (part G J) Tor := by
    rw [←o]
    rintro y (t|rfl)
    · exact l _ t
    exact h
  rw [k] at m
  have c : part G J x := by rw [←o];exact .inr rfl
  exact v ⟨1,by rw [Exponents.first];exact Cyclic.seed (w J (below_raw r m) s
    (below_raw j i) _ c),by rwa [Exponents.first]⟩
end Essential
end Interval
end IU1636.Relative
