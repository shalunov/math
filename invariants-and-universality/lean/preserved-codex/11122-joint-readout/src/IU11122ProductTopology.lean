import IU11122InternalEvents

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def AgreeOn (V : ZFCModel.{0}) (d e f : V.obj) :=
  ∀ i, V.mem i d → ∃ v, V.atPair e i v ∧ V.atPair f i v

/-- Product topology: a neighbourhood can specify finitely many
Baire digits and finitely many individual bits, all in the model. -/
def JointOpen (V : ZFCModel.{0}) (ω J X a : V.obj) :=
  V.sub a X ∧ ∀ z e b, V.mem z a → z = V.ordered e b →
    ∃ d u, FiniteSubset V.toSets d ω ∧ FiniteSubset V.toSets u J ∧
      ∀ y f c, V.mem y X → y = V.ordered f c →
        AgreeOn V d e f → AgreeOn V u b c → V.mem y a

theorem dJointOpen (V : ZFCModel.{0}) (ω J X a : Nat) :
    V.D (fun z => JointOpen V (z ω) (z J) (z X) (z a)) := by
  unfold JointOpen AgreeOn
  repeat' first | apply dFin | apply D.sub | apply D.orderedEq | apply D.atPair |
    apply D.atom | apply D.both | apply D.every | apply D.some | apply D.imp

def BorelProduct (V : ZFCModel.{0}) (J X b : V.obj) :=
  Inputs V J X ∧ Generated V.toSets X b (JointOpen V V.omega J X)

theorem generate_class {P : (Nat → V.obj) → V.obj → Prop}
    (h : ∀ (idx : Nat → Nat) i, V.D (fun s => P (fun k => s (idx k)) (s i)))
    (env : Nat → V.obj) (sub : ∀ a, P env a → V.sub a X) :
    ∃ b, Generated V.toSets X b (P env) := by
  obtain ⟨B,hB⟩ := V.cut (V.power X) (push X (push V.omega env))
    (fun z => ∀ c, Closed V (z 1) (z 2) c →
      (∀ e, P (fun n => z (n+3)) e → V.mem e c) → V.mem (z 0) c) (by
        apply D.every; apply D.imp (dClosed V 2 3 0)
        apply D.imp _ (D.atom V 1 0)
        apply D.every; exact (h (fun n => n+5) 0).imp (D.atom V 0 1))
  have test (a) : V.mem a B ↔ V.sub a X ∧ ∀ c, Sigma V.toSets X c →
      (∀ e, P env e → V.mem e c) → V.mem a c := by
    refine (hB _).trans (and_congr (V.laws.power_spec _ _) ?_)
    exact forall_congr' fun _ => imp_congr (closed_iff (V := V)) Iff.rfl
  refine ⟨B,⟨fun a m => (V.laws.power_spec _ _).mpr ((test _).mp m).1,
    (test _).mpr ⟨fun _ m => m, fun _ s _ => s.2.1⟩,?_,?_⟩,
    fun a p => (test _).mpr ⟨sub _ p,fun _ _ g => g a p⟩,
    fun c s g a ma => ((test _).mp ma).2 c s g⟩
  · intro a d e ma md diff
    obtain ⟨ax,am⟩ := (test _).mp ma
    have dm := ((test _).mp md).2
    exact (test _).mpr ⟨fun z hz => ax _ ((diff _).mp hz).1,fun c hc all =>
      hc.2.2.1 _ _ _ (am c hc all) (dm c hc all) diff⟩
  · intro f a m u
    refine (test a).mpr ⟨?_,?_⟩
    · intro z hz
      obtain ⟨n,hn,mz⟩ := (u _).mp hz
      exact ((test _).mp (m.2 n hn).1).1 _ mz
    · intro c hc all
      exact hc.2.2.2 f a ⟨m.1,fun i hi =>
        ⟨((test _).mp (m.2 i hi).1).2 c hc all,(m.2 i hi).2⟩⟩ u

theorem make_borel_product (V : ZFCModel.{0}) (J : V.obj) :
    ∃ X b, BorelProduct V J X b := by
  obtain ⟨X,hX⟩ := inputs_exist V J
  obtain ⟨b,hb⟩ := generate_class (V := V) (X := X)
    (P := fun s => JointOpen V (s 0) (s 1) (s 2))
    (fun idx i => dJointOpen V (idx 0) (idx 1) (idx 2) i)
    (push V.omega (push J (V.env X))) (fun _ h => h.1)
  exact ⟨X,b,hX,hb⟩

theorem obs_step (lx : Lexicon V J A L) (bp : BorelProduct V J X b)
    (up : Bool) (q : V.obj) (mn : V.mem n V.omega) :
    Observed V X b (fun z => StepTest V up L z q n) := by
  obtain ⟨a,ha⟩ := V.cut X (push L (push q (V.env n))) (fun z =>
    StepTest V up (z 1) (z 0) (z 2) (z 3)) (dStepTest V up 1 0 2 3)
  refine ⟨a,bp.2.2.1 _ ⟨fun _ m => ((ha _).mp m).1,?_⟩,
    fun z mz => (ha z).trans (and_iff_right mz)⟩
  rintro z e c m rfl
  obtain ⟨mz,e',c',v',eq',lk,h⟩ := (ha _).mp m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
  obtain ⟨_,_,eq,me,mc⟩ := (bp.1 _).mp mz
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  obtain ⟨u,fin,tr⟩ := local_lookup lx me mc mn lk
  refine ⟨V.singleton n,u,finite_singleton V.laws mn,fin,?_⟩
  rintro y f g my rfl ed ag
  obtain ⟨_,_,eq,mf,mg⟩ := (bp.1 _).mp my
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  obtain ⟨v,en,fn'⟩ := ed n ((singleton_iff V.laws _ _).mpr rfl)
  refine (ha _).mpr ⟨my,_,_,_,rfl,tr _ _ mf mg ((map_at me en).trans (map_at mf fn').symm) ?_,h⟩
  intro i hi
  obtain ⟨v,ei,fi⟩ := ag _ hi
  exact (map_at mc ei).trans (map_at mg fi).symm

end
end IU11122
