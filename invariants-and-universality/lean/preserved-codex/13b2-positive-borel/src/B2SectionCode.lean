import B2ArenaData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

def takeBits (V : ZFCModel.{0}) (x n u : V.obj) :=
  ∀ j, V.mem j u ↔ V.mem j n ∧ V.mem j x

/-- An entry of the single in-model tree, at two bit prefixes
    and one ordinal word. Both prefixes have the word's length. -/
def sectionEntry (V : ZFCModel.{0}) (T x y n w : V.obj) :=
  ∃ a b u v z, takeBits V x n a ∧ takeBits V y n b ∧
    u = V.ordered b w ∧ v = V.ordered a u ∧ z = V.ordered n v ∧ V.mem z T

def twiceUnion (V : ZFCModel.{0}) (T : V.obj) := V.sUnion (V.sUnion T)

theorem twiceUnion.right (h : V.mem (V.ordered a b) T) : V.mem b (twiceUnion V T) :=
  (V.laws.union_spec _ _).mpr ⟨V.pair a b,(V.laws.union_spec _ _).mpr
    ⟨_,h,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

def entryBank (V : ZFCModel.{0}) (T : V.obj) :=
  twiceUnion V (twiceUnion V (twiceUnion V T))

theorem sectionEntry.bounded (h : sectionEntry V T x y n a) : V.mem a (entryBank V T) := by
  obtain ⟨b,c,u,v,z,_,_,rfl,rfl,rfl,t⟩ := h
  exact twiceUnion.right (twiceUnion.right (twiceUnion.right t))

theorem sectionEntry.level (V : ZFCModel.{0}) (T x y n : V.obj) :
    ∃ W, V.mem W (V.power (entryBank V T)) ∧ ∀ w, V.mem w W ↔ sectionEntry V T x y n w := by
  obtain ⟨W,h⟩ := V.cut (entryBank V T) (push T (push x (push y (V.env n))))
    (fun s => sectionEntry V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold sectionEntry takeBits; sets16410)
  exact ⟨W,(V.laws.power_spec _ _).mpr (fun _ v => ((h _).mp v).1),fun w =>
    (h w).trans ⟨And.right,fun b => ⟨sectionEntry.bounded b,b⟩⟩⟩

def exactSection (V : ZFCModel.{0}) (T x y L : V.obj) :=
  V.Map L V.omega (V.power (entryBank V T)) ∧
    ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app L n) ↔ sectionEntry V T x y n w

theorem exactSection.make (V : ZFCModel.{0}) (T x y : V.obj) : ∃ L, exactSection V T x y L := by
  obtain ⟨R,r⟩ := V.relate V.omega (V.power (entryBank V T)) (push T (push x (V.env y)))
    (fun s => ∀ w, V.mem w (s 1) ↔ sectionEntry V (s 2) (s 3) (s 4) (s 0) w)
    (by unfold sectionEntry takeBits; sets16410)
  exact select r (fun n _ => sectionEntry.level V T x y n)


end IU13B2.Dyadic.InternalTree.Loom
