import B2TallColumns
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

open GuardedCode
variable {G : SharpEMDecoder V} {i j n m e r z E : V.obj}
variable {p q : V.obj → V.obj → V.obj → Prop}

def columnRead (G : SharpEMDecoder V) (L e i : V.obj)
    (p : V.obj → V.obj → V.obj → Prop) :=
  ∀ {H m f g}, Program V G.P H m f g → Keeps V L e H f →
    ∀ {A U C E S a}, sharpEMTicketFrame V A U C E S → V.Map a V.omega U →
      (V.atPair S (root V f g i) a ↔ p A U a)

theorem columnRead.keep (h : columnRead G L e i p) (k : Keeps V L e H f) :
    columnRead G H f i p :=
  fun ext more => h ext (k.trans more)

theorem columnRead.imp (pr : Program V G.P L n e r) (il : V.mem i L) (jl : V.mem j L)
    (u : columnRead G L e i p) (v : columnRead G L e j q) :
    ∃ f g, Program V G.P (V.succ n) (V.succ n) f g ∧ Keeps V L e (V.succ n) f ∧
      columnRead G (V.succ n) f n (fun A U a => p A U a → q A U a) := by
  obtain ⟨f,g,s,k,b⟩ := pr.addImp il jl
  refine ⟨f,g,s,k,?_⟩
  intro H m F w ext more A U C E S a fr am
  exact (ext.imp pr.bound (pr.index il) (pr.index jl) (more.row (selfSucc _ _) b) fr am).trans
    (imp_congr (u ext (k.trans more) fr am) (v ext (k.trans more) fr am))

def columnForall (V : ZFCModel.{0}) (p : V.obj → V.obj → V.obj → Prop)
    (A U a : V.obj) :=
  ∀ y, V.mem y U → ∀ b, V.Map b V.omega U → sharpAssignmentPush V a b y → p A U b

theorem columnRead.all (pr : Program V G.P L n e r) (il : V.mem i L)
    (u : columnRead G L e i p) :
    ∃ f g, Program V G.P (V.succ n) (V.succ n) f g ∧ Keeps V L e (V.succ n) f ∧
      columnRead G (V.succ n) f n (columnForall V p) := by
  obtain ⟨f,g,s,k,b⟩ := pr.addAll il
  refine ⟨f,g,s,k,?_⟩
  intro H m F w ext more A U C E S a fr am
  rw [ext.forallAt ((more.reads _ _ _ (selfSucc _ _)).mp b) fr am]
  exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun _ =>
    imp_congr_right fun bm => imp_congr_right fun _ => u ext (k.trans more) fr bm

end IU13B2.Dyadic.InternalTree.Loom
