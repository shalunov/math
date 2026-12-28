import ValuesSequences1636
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
namespace Values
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}
open FiniteForm (Axis Form Word Aligned Input Labels Triple run feed)
variable {O : Output V} {J : Engine O} {A₀ : Cube J.C.H V.omega}

variable (J : Engine O) (B : Cube J.C.H V.omega) (C : Cube G V.omega) (n : V.N)

theorem shared (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (a : Abelian G) (u : V.AtMost G.carrier (V.power V.omega))
    {φ : Point C.H → Point O.group} (d : Internal φ) (l : Linear C n φ) :
    ∃ p : Arrow G J.C.H, Function.Injective p.val ∧
      ∀ x z, (∀ i, i ≤ n → atN B z i = p.val (atN C x i)) → J.base B n z = φ x := by
  let R := repeatAt V n.next.val
  have h (i) (t : V.mem i n.next.val) :
      Axis V G.carrier (R G.carrier) (R G.mul) i := by
    unfold R Axis
    rw [at_repeat _ t,at_repeat _ t]
    exact ⟨fun _ s => s,G,rfl,rfl,a⟩
  have b : V.AtMost G.carrier V.omegaTwo := by
    obtain ⟨f,g,i,_⟩ := c
    exact IU16410.ZFCModel.trans u ⟨f,g,i⟩
  obtain ⟨K,k,e⟩ := J.representation B c b h
    (φ:=fun t => φ (fill C t)) (fun t => (d (fillD C t)).val) (form C n l)
  obtain ⟨q,r⟩ := J.U.accepts G a u
  obtain ⟨f,w,y⟩ := FiniteForm.input q
  have t (i) (v : V.mem i n.next.val) : Input J.U.H G.carrier G.mul (V.ev K i) := by
    have j := k i v
    rwa [at_repeat _ v,at_repeat _ v] at j
  let p : Arrow G J.C.H :=
    ⟨fun x => rowOf J.C n K f x.v,
     fun x => rowD J.C n (DF.const _ _) (DF.const _ _) x.val,
     fun x z => by rw [FiniteForm.atom_product,row_times _ _ _ t w x.mem z.mem]⟩
  have j (x z) (s : V.mem x G.carrier) (m : V.mem z G.carrier) (a : V.ev f x = V.ev f z) :
      x = z := by
    let v : Point G := ⟨x,s⟩
    let w : Point G := ⟨z,m⟩
    have i : q.val v = q.val w := Point.ext (by rw [←y,←y];exact a)
    exact congrArg Point.v (r i)
  refine ⟨p,fun x z i => Point.ext (row_inj _ _ _ w.1 j x.mem z.mem i),?_⟩
  intro x z m
  obtain ⟨s,g,b⟩ := truncate C n x
  refine (e s g z ?_).trans (l.1 _ _ ?_)
  · intro i v
    rw [m i v,b i v]
    change J.C.get (rowOf _ _ _ _ _) i.val = _
    rw [at_row _ _ _ _ i.nat,key,ite_eq_left (show V.mem i.val n.next.val from N.lt_next_iff.mpr v)]
  intro i v
  rw [at_fill,b i v,Point.read_v]

end Values
end Interval
end IU1636.Relative
