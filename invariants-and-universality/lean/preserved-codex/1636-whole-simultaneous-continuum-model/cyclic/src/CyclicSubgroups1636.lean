import DiscreteRelative1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Definable (B : Point G → Prop) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DP 𝒞 (fun x => B (u x))

def Sub (B : Point G → Prop) :=
  B 1 ∧ (∀ x y, B x → B y → B (x*y)) ∧ ∀ x, B x → B x⁻¹

def Group (B : Point G → Prop) := Definable B ∧ Sub B

def part (G : GroupCode V) (A : V.obj) (x : Point G) := V.mem x.v A

theorem partD (G : GroupCode V) (A : V.obj) : Definable (part G A) :=
  fun d => DP.mem d.val (DF.const _ _)

theorem Definable.code (h : Definable B') :
    ∃ A, V.sub A G.carrier ∧ B' = part G A := by
  obtain ⟨A,e⟩ := V.defineSet G.carrier (fun x => B' (Point.read G x))
    (h (DG.read (DF.input V)))
  refine ⟨A,fun _ m => ((e _).mp m).1,?_⟩
  funext x
  apply propext
  simp only [part,e,Point.read_v,and_iff_right x.mem]

theorem subDP (G : GroupCode V) {u : 𝒳 → V.obj} (d : DF 𝒞 u) :
    DP 𝒞 (fun x => Sub (part G (u x))) := by
  unfold Sub part
  apply DP.both (DP.mem (DF.const _ _) d)
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply DP.imp (DP.mem (DG.read (G:=G) DF.here1).val d.up.up)
    apply DP.imp (DP.mem (DG.read (G:=G) (DF.here _)).val d.up.up)
    apply DP.mem _ d.up.up
    expo1636
  apply IU16410.DP.allG
  exact (DP.mem (DG.read (G:=G) (DF.here _)).val d.up).imp (DP.mem (by expo1636) d.up)

theorem Group.one (h : Group B') : B' 1 := h.2.1
theorem Group.times (h : Group B') (u : B' x') (v : B' y') : B' (x'*y') := h.2.2.1 _ _ u v
theorem Group.inv (h : Group B') (u : B' x') : B' x'⁻¹ := h.2.2.2 _ u

theorem Group.pow (h : Group B') (u : B' x') (n : V.N) : B' (power x' n) := by
  refine N.ind (P:=fun i => B' (power x' i)) (h.1 (by expo1636)) (by rw [start];exact h.one) ?_ n
  intro i b
  rw [step]
  exact h.times b u

def Periodic (K : Point G → Prop) (x : Point G) (d : V.N) :=
  K (power x d) ∧ ∀ n : V.N, K (power x n) → ∃ k, n = d*k

theorem Group.period (h : Group B') (x : Point G) : ∃ d, Periodic B' x d := by
  let R (a b : Point G) := B' a ∧ b=1
  have f : Formula R := fun u v => (h.1 u).both (IU16410.DP.eqG v (DG.const _ _))
  have p : Plane R := by
    refine ⟨⟨h.one,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨h.times a b,mul_one 1⟩
    rintro _ _ ⟨a,rfl⟩
    exact ⟨h.inv a,inv_one⟩
  obtain ⟨d,⟨_,e,_⟩,w⟩ := p.period f x
  exact ⟨d,e,fun i v => w i ⟨1,v,rfl⟩⟩

end Cyclic
end Interval
end IU1636.Relative
