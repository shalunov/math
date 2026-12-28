import RecordsPass1636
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
namespace Records
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion

structure Coding (s : Cosets.Layer G) (c : Character s.K D') (X : V.obj) where
  val : Point G → V.obj
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DF 𝒞 (fun z => val (u z))
  get : V.obj → Point G
  read : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → V.obj}, DF 𝒞 u → DG 𝒞 (fun z => get (u z))
  sub : V.sub X (world D')
  mem : ∀ x, V.mem (val x) X
  onto : ∀ y, V.mem y X → ∃ x, val x = y
  back : ∀ x, get (val x) = x
  region_iff : ∀ x, region V (val x) ↔ s.K x
  value : ∀ x, token V (val x) = (c.val x).v

theorem coding (s : Cosets.Layer G) (c : Character s.K D') (b : V.AtMost G.carrier V.omegaTwo) :
    ∃ X, Nonempty (Coding s c X) := by
  obtain ⟨F,J,m,r⟩ := Palette.inverse b
  let z (x : Point G) := if s.K x then V.empty else V.one
  let label (x : Point G) := V.ordered (z x) (V.ordered (V.ev F x.v) (c.val x).v)
  have d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DF 𝒞 (fun t => label (u t)) :=
    by
      intro _ _ u a
      unfold label z
      apply DF.ordered _ (((DF.const _ F).ev a.val).ordered (c.df a).val)
      apply branch (P:=fun t => s.K (u t)) (s.central.sub.1 a.up) (DF.const _ _) (DF.const _ _)
  have l (x) : V.mem (label x) (world D') := by
    apply pair_mem _ (pair_mem (ev_mem m x.mem) (c.val x).mem)
    unfold z
    split
    · exact (two_tags V).1
    exact (two_tags V).2.1
  obtain ⟨X,e⟩ := V.defineSet (world D') (fun i => ∃ x : Point G, label x=i) (by
    apply IU16410.DP.exG
    exact DP.eq (d (DG.read (DF.here _))) DF.input1)
  refine ⟨X,⟨⟨label,d,fun y => Point.read G (V.ev J (π₀ V (π₁ V y))),
    fun a => DG.read ((DF.const _ _).ev (fieldDF _ false (fieldDF _ true a))),
    fun _ p => ((e _).mp p).1,fun x => (e _).mpr ⟨l x,_,rfl⟩,fun _ p => ((e _).mp p).2,
    ?_,?_,?_⟩⟩⟩
  · intro x
    simp only [label,π₁_pair,π₀_pair,r _ x.mem,Point.read_v]
  · intro x
    simp only [region,label,π₀_pair]
    unfold z
    split
    · rename_i a;exact ⟨fun _ => a,fun _ => rfl⟩
    rename_i a;exact ⟨fun p => ((two_tags V).2.2 p.symm).elim,fun p => (a p).elim⟩
  intro x
  simp only [token,label,π₁_pair]
end Records
end Interval
end IU1636.Relative
