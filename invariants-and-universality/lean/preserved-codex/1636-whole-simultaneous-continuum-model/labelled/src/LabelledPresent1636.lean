import LabelledGuests1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

theorem scalar_laws (d : TripleFree Q γ) :
    Derivation.Linear V.toSets s.base s.A s.B s.e Q.X (command Q γ) := by
  unfold Derivation.Linear
  simp only [cmd_s,cmd1,cmd0]
  exact ⟨fun _ _ _ _ _ _ => True.intro,fun _ h => Q.unit h,
    fun _ _ _ a b c => ⟨Q.prod a b c,Q.sum a b c⟩,
    fun _ _ _ a b c => ⟨Q.dist a b c,(d.left c).smul a b,(d.right b).smul a c⟩⟩

theorem ring_laws (d : TripleFree Q γ) :
    Laws V.toSets s.base s.A s.B s.e Q.X Q.O (command Q γ) := by
  unfold Laws
  simp only [cmd_s,cmd2,cmd1,cmd0]
  exact ⟨fun _ _ _ a b c => Q.assoc a b c,fun _ _ a b => Q.comm a b,fun _ a => Q.right a,
    fun _ _ _ _ => True.intro,fun _ a => minus_eq Q a,fun _ _ _ a b c => (d.right a).add b c,
    fun _ _ _ a b c => (d.left c).add a b,fun _ _ _ a b c => (d.xyz a b c).trans (d.zxy b c a).symm,
    fun _ _ _ _ _ _ => True.intro,fun _ _ a => Q.unit a,fun _ _ _ a b c => Q.prod a b c,fun _ _ _ a b c => Q.sum a b c,
    fun _ _ _ a b c => Q.dist a b c,fun _ _ _ a b c => (d.left c).smul a b,
    fun _ _ _ a b c => (d.right b).smul a c⟩

theorem presentation (a : Alphabet V.toSets s.base L) (d : Legal Q L E lie γ) :
    ∃ H M, DisplaysOps V L Q.X H (command Q γ) ∧
      Fits V.toSets s.base s.A s.B s.e L E Q.X Q.O H M ∧ Represents V Q.X M γ := by
  obtain ⟨H,c⟩ := make_chart (cmdDF d.df Q) (cmd_closed d.toBilinear a)
  obtain ⟨M,t⟩ := tabulate d.df (X:=Q.X) (fun _ _ a b => (d.right a).into b)
  have u := Expansion.compare (μ:=command Q γ) a Q.zero (run_closed c.chart) c.atSlot
  refine ⟨H,M,c,⟨c.chart,t.table,Q.zero,?_,reflect u (.inr ⟨s.z,s.ok⟩) (ring_laws d.toTripleFree),
    (equations (fun _ k _ _ a b => c.atSlot k a b)).mpr d.models⟩,t⟩
  intro x y p q
  rw [c.atSlot u.mul p q,cmd0,t.same p q]

theorem addition (Q : Space s) : ∃ J I, Conjugation.GroupOn V.toSets Q.X J Q.O I ∧
    Represents V Q.X J Q.plus ∧ ∀ x, V.mem x Q.X → V.app I x = Q.scale (minus s) x := by
  obtain ⟨J,t⟩ := tabulate Q.dp Q.add
  obtain ⟨I,m,e⟩ := V.func Q.X Q.X (Q.scale (minus s)) (Q.ds (DF.const _ _) (DF.input _))
    (fun _ a => Q.smul (minus_mem s) a)
  have w (x) (a : V.mem x Q.X) := (ev_map m a).symm.trans (e x a)
  refine ⟨J,I,⟨t.table,m,Q.zero,?_,?_,?_⟩,t,w⟩
  · intro x y z a b c
    rw [t.same a b,t.same b c,t.same (Q.add a b) c,t.same a (Q.add b c),Q.assoc a b c]
  · intro x a
    exact ⟨(t.same Q.zero a).trans (Q.left a),(t.same a Q.zero).trans (Q.right a)⟩
  intro x a
  rw [w _ a,t.same (Q.smul (minus_mem s) a) a,t.same a (Q.smul (minus_mem s) a),
    Q.comm (Q.smul (minus_mem s) a) a,minus_eq Q a]
  exact ⟨rfl,rfl⟩

end Labelled
end Interval
end IU1636.Relative
