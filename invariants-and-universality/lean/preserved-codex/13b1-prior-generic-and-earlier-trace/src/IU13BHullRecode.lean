import IU13BHullContact

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}


def Table (V : ZFCModel.{0}) (P b π v R U : V.obj) :=
  V.Rel V.omega P U (fun i p => ∃ n x, V.mem n V.omega ∧ V.atPair b n x ∧
    V.atPair R x p ∧ Bit V π v i n)

theorem table (V : ZFCModel.{0}) (P b π v R : V.obj) : ∃ U, Table V P b π v R U := by
  obtain ⟨U,h⟩ := V.relate V.omega P (push V.omega (push b (push R (push π (V.env v)))))
    (fun s => ∃ n x, V.mem n (s 2) ∧ V.atPair (s 3) n x ∧ V.atPair (s 4) x (s 1) ∧
      Bit V (s 5) (s 6) (s 0) n) (by unfold Bit Address; int16410)
  exact ⟨U,h⟩

theorem table_read (m : V.Map b V.omega A) (w : Table V P b π v R U)
    (g : ∀ p ∈ G, V.mem p P) (j : V.mem n V.omega) :
    Bank13B2.read V G U n ↔ Scan V π v (Stream V b (Pull V A R G)) n := by
  constructor
  · rintro ⟨p,i,e⟩
    obtain ⟨l,x,k,u,r,a⟩ := (w.2 _ _ j (g _ i)).mp e
    rw [←map_at m u] at r
    exact ⟨_,⟨k,(m.2 _ k).1,p,i,r⟩,a⟩
  rintro ⟨l,⟨k,_,p,i,r⟩,a⟩
  exact ⟨p,i,(w.2 _ _ j (g _ i)).mpr ⟨l,_,k,(m.2 _ k).2,r,a⟩⟩

def Spells (M : Presentation Ω) (U τ : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω G, real (extension M g) (g.name τ) ∧
    ∀ i, V.mem i V.omega → (g.mem (check M g i) (g.name τ) ↔ Bank13B2.read V G U i)

theorem spells (M : Presentation Ω) (U : V.obj) : ∃ τ, Spells M U τ := by
  obtain ⟨τ,u⟩ := TraceName.marked M V.omega U
  refine ⟨τ,?_⟩
  intro G g
  let e := checkInclusion M g
  refine ⟨((extension M g).laws.power_spec _ _).mpr ?_,?_⟩
  · intro z i
    obtain ⟨j,k,rfl,_⟩ := (u g _).mp i
    exact (Reading.digit e _).mpr ⟨j,k,rfl⟩
  intro i k
  constructor
  · intro b
    obtain ⟨n,_,p,a⟩ := (u g _).mp b
    exact e.inj n i p ▸ a
  exact fun a => (u g _).mpr ⟨i,k,rfl,a⟩

end IU13B1.Hulls
