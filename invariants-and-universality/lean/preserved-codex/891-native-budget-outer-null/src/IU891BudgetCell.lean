import IU891TimedCategory
import IU891CoinCylinder
import IU881Grid

/-! The level event is a set of binary graphs. Its partition key is the
    actual set of one positions below n on the decoded native tape. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Borels Probability PositiveAt OuterNull
  Cylinder DisjointIn JoinSet)
open IU821FO (pow pow_pos stretch)
noncomputable section
namespace IU891.Timed.Budget
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {M : Model.{u}} {X Y O a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {p q : Γ → N M}

theorem preV (hn : Num A p) (hx : V A L) :
    V A (fun t => pre (p t) (L t)) :=
  vcut (p:=fun t i => M.mem i (L t)) hn.v ((V.last A).mem hx.up)

def traceAt (n : N M) (x : M.obj) := pre n (decode M x).v

theorem traceV (hn : Num A p) (hx : V A L) :
    V A (fun t => traceAt (p t) (L t)) := preV hn (vDecode hx).v

def cells (n : N M) (X : M.obj) :=
  cut M (bits M) fun x => M.mem (traceAt n x) X

def cell (n : N M) (w : M.obj) :=
  cut M (bits M) fun x => traceAt n x = w

theorem cellsV (hn : Num A p) (hX : V A L) :
    V A (fun t => cells (p t) (L t)) :=
  vcut (p:=fun t x => M.mem (traceAt (p t) x) (L t)) (V.const _)
    ((traceV hn.up (V.last A)).mem hX.up)

theorem cells_mem : M.mem x (cells n X) ↔ M.mem x (bits M) ∧ M.mem (traceAt n x) X :=
  mem_cut _ ((traceV (Num.const n) (V.root M)).mem (V.const X)) x

theorem cell_mem : M.mem x (cell n w) ↔ M.mem x (bits M) ∧ traceAt n x = w :=
  mem_cut _ ((traceV (Num.const n) (V.root M)).eq (V.const w)) x

theorem cells_empty (n : N M) : cells n M.empty = M.empty :=
  M.ext _ _ fun x => ⟨fun e => (M.empty_spec _ (cells_mem.mp e).2).elim,
    fun e => (M.empty_spec x e).elim⟩

theorem attach_cell (n : N M) (h : ¬ M.mem w X) :
    DisjointIn (cells n X) (cell n w) ∧ JoinSet (cells n (tag M X w)) (cells n X) (cell n w) := by
  constructor
  · intro x a b
    have u := (cells_mem (x:=x) |>.mp a).2
    rw [(cell_mem (x:=x) |>.mp b).2] at u
    exact h u
  · intro x
    change M.mem x (cells n (tag M X w)) ↔ M.mem x (cells n X) ∨ M.mem x (cell n w)
    rw [cells_mem,tag_mem,cells_mem,cell_mem,and_or_left]

theorem pre_iff (n : N M) (z u : Real M) (hw : M.sub u.v n.v) :
    pre n z.v = u.v ↔ IU821FO.Agree z u n := by
  have e := pre_same n z.v
  constructor
  · intro h i hi
    rw [h] at e
    unfold bit
    simp only [e i hi]
  · intro h
    apply word_eq _ (pre_ext n z.v).1 hw
    intro i hi
    refine (e i hi).trans ?_
    have g := h i hi
    by_cases a : M.mem i.v z.v <;> by_cases b : M.mem i.v u.v <;>
      simp [bit,a,b,(show (1 : N M) ≠ 0 from sn _),Ne.symm (show (1 : N M) ≠ 0 from sn _)] at g ⊢

theorem graph_cell (hw : M.sub w n.v) :
    ∃ t, MapTo t n.v M.two ∧ Cylinder (cell n w) t (bits M) := by
  let u : Real M := ⟨w,fun i h => (omega M).closed (zf M) n.ok i (hw _ h)⟩
  obtain ⟨t,ht,e⟩ := short_exists (graph_real u) n.ok
  refine ⟨t,ht,fun x => (cell_mem (n:=n) (w:=w) (x:=x)).trans (and_congr_right ?_)⟩
  intro hx
  have g := (bits_spec x).mp hx
  refine (pre_iff n (decode M x) u hw).trans ?_
  exact ((sub_agrees (n:=n) (v:=decode M x) ht e).symm.trans
    (by rw [encode_decode g]))

theorem single_mass (h : IU822Internal.fairCoin μ) (hw : M.sub w n.v) :
    BorelSet (cell n w) (bits M) M.omega ∧
    ¬ PositiveAt μ (cell n w) (1 : N M).v (pow n).v := by
  obtain ⟨t,ht,e⟩ := graph_cell hw
  have c := graph_cantor M
  exact ⟨(borel_iff c).mp (as_cylinder c ⟨_,_,two_binary M,n.ok,ht⟩ e),
    fun p => ir (pow n) ((cylinder_mass h c n ht e 1 n).mp p)⟩

end IU891.Timed.Budget
