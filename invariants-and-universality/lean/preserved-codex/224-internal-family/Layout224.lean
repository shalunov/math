import Placement224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}


def Numbering (M : Model.{u}) (I t : M.obj) := Maps M I M.omega t ∧
  ∀ i j, M.mem i I → M.mem j I → read M t i = read M t j → i = j

def fst (M : Model.{u}) (x : M.obj) := pick M.empty fun i => ∃ j, x = M.ordered i j
def snd (M : Model.{u}) (x : M.obj) := pick M.empty fun j => ∃ i, x = M.ordered i j

def key (M : Model.{u}) (t x : M.obj) :=
  cp (asN M (read M t (fst M x))) (asN M (snd M x))

def layout (M : Model.{u}) (I t : M.obj) :=
  graph M (Cross M I M.omega) fun x => (key M t x).v

variable [Logic M] {I t : M.obj}

theorem unpack {x : M.obj} (hx : M.mem x (Cross M I M.omega)) :
    ∃ i, M.mem i I ∧ ∃ n : N M, x = M.ordered i n.v := by
  unfold Cross at hx
  obtain ⟨_,i,j,a,b,c⟩ := (on_iff _ (p:=fun z => ∃ i j,
    M.mem i I ∧ M.mem j M.omega ∧ z = M.ordered i j) (by code224) _).mp hx
  exact ⟨i,a,⟨j,b⟩,c⟩

theorem parts (i j : M.obj) :
    fst M (M.ordered i j) = i ∧ snd M (M.ordered i j) = j := by
  have p {a} (h : ∃ b, M.ordered i j = M.ordered a b) : a = i :=
    (Logic.op h.choose_spec).1.symm
  have q {b} (h : ∃ a, M.ordered i j = M.ordered a b) : b = j :=
    (Logic.op h.choose_spec).2.symm
  exact ⟨p (unique ⟨i,j,rfl⟩ (fun _ _ h k => (p h).trans (p k).symm)),
    q (unique ⟨j,i,rfl⟩ (fun _ _ h k => (q h).trans (q k).symm))⟩

variable [Moves M]

theorem keyV (t : M.obj) : Num (base M) (key M t) := by
  have a : V (base M) (fst M) := by
    unfold fst; apply Logic.sel; exact Logic.fixed _; code224
  have b : V (base M) (snd M) := by
    unfold snd; apply Logic.sel; exact Logic.fixed _; code224
  exact pairN (Moves.norm (Logic.get (Logic.fixed t) a)) (Moves.norm b)

theorem key_read (t i : M.obj) (n : N M) :
    key M t (M.ordered i n.v) = cp (asN M (read M t i)) n := by
  rw [key,(parts i n.v).1,(parts i n.v).2,Moves.asN]

theorem numbered (a : Numbering M I t) : Layout M I (layout M I t) := by
  have v : V (base M) (fun x => (key M t x).v) := keyV t
  unfold layout
  refine ⟨⟨fun i h => by rw [lookup v h]; exact (key M t i).ok,fun z => ?_⟩,?_⟩
  · rw [graph_iff _ v]
    exact ⟨fun ⟨i,h,a⟩ => ⟨i,h,by rw [lookup v h,a]⟩,
      fun ⟨i,h,a⟩ => ⟨i,h,by rwa [lookup v h] at a⟩⟩
  intro x y hx hy e
  rw [lookup v hx,lookup v hy] at e
  obtain ⟨i,hi',n,rfl⟩ := unpack hx
  obtain ⟨j,hj,m,rfl⟩ := unpack hy
  have u := congrArg (asN M) e
  rw [Moves.asN,Moves.asN,key_read,key_read] at u
  have b := congrArg (lo (M:=M)) u
  have c := congrArg (hi (M:=M)) u
  rw [Moves.l,Moves.l] at b
  rw [Moves.r,Moves.r] at c
  have d (i) (h : M.mem i I) : (asN M (read M t i)).v = read M t i :=
    congrArg N.v (Moves.asN ⟨_,a.1.1 i h⟩)
  rw [a.2 _ _ hi' hj (by rw [← d i hi',← d j hj,b]),c]

theorem physical_bit (a : Numbering M I t) {i : M.obj} (h : M.mem i I)
    (x : Real M) (n : N M) :
    M.mem n.v (read M (rows M I (layout M I t) x.v) i) ↔
      M.mem (cp (asN M (read M t i)) n).v x.v := by
  rw [row_bit (numbered a) x h n]
  change M.mem (read M (graph M (Cross M I M.omega) fun z => (key M t z).v)
    (M.ordered i n.v)) x.v ↔ _
  rw [lookup (f:=fun z => (key M t z).v) (keyV t) ((cross_mem _ _ _ _).mpr ⟨h,n.ok⟩),key_read]

end IU224
