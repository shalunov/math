import IU891TimedTests
import IU891CoinCylinder

/-! Keep the actual prefix indices, using the original vector/quotient
    at each index. Child extensions become literal native snocs. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

open IU891.Ordered
open IU.SmallTests (Probability Prefix Child)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R : Γ → Real M}
variable {W T : Word M} {G H F μ B : M.obj} {i k : N M}

def schedule (W : Word M) (n : N M) (μ : M.obj) :=
  graphOn M n.v fun i => if M.mem i W.tags then μ else M.empty

theorem schedule_read : Get (schedule W n μ) x y ↔
    M.mem x n.v ∧ y = if M.mem x W.tags then μ else M.empty := by
  rw [get_iff,schedule,mem_graph _ (V.ite ((V.root M).mem (V.const _)) (V.const _) (V.const _))]
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨rfl,v⟩ := op_inj (M:=M) e
    exact ⟨hj,v⟩
  · exact fun e => ⟨x,e.1,by rw [e.2]⟩

theorem scheduled (W : Word M) (n : N M) (h : Probability μ (bits M) M.omega) :
    Prefix (schedule W n μ) n.v (bits M) M.omega := by
  have d := V.ite ((V.root M).mem (V.const W.tags)) (V.const μ) (V.const M.empty)
  have m := maps_graph (X:=n.v) (Y:=M.pair μ M.empty) d (fun x _ =>
    (M.pair_spec _ _ _).mpr (by split <;> simp))
  refine ⟨n.ok,(map_iff.mpr m).1,fun i q g => ?_⟩
  rw [(schedule_read.mp g).2]
  split
  · exact Or.inr h
  · exact Or.inl M.empty_spec

def inputAt (W : Word M) (i : N M) (z : Real M) :=
  if M.mem i.v W.tags then vector M (W.rows i) (read M W.params i.v) z else IU882.cls z

theorem inputV (W : Word M) (hi : Num A j) (hr : RV A R) :
    V A (fun t => inputAt W (j t) (R t)) := by
  apply V.ite (hi.v.mem (V.const W.tags)) _ (IU882.vCls hr)
  apply vgraph ((V.const W.indices).rd hi.v)
  exact V.degree (joinV (RV.view (((V.const W.params).rd hi.up.v).rd (V.last _)))
    (rowV hr.up (Num.norm (V.last _))))

theorem input_mem (hi : i < W.n) (z : Real M) : M.mem (inputAt W i z) (space W.w i) := by
  unfold inputAt
  split
  next t =>
    rw [(W.random _ hi t).domain]
    exact vector_in _ _ _
  next t =>
    rw [(W.category _ hi t).domain]
    exact (IU882.q_spec _).mpr ⟨z,rfl⟩

def replay (W : Word M) (n : N M) (x : M.obj) :=
  graphOn M n.v fun i => inputAt W (asN M i) (decode M (read M x i))

theorem replayV (W : Word M) (hn : Num A j) (hx : V A L) :
    V A (fun t => replay W (j t) (L t)) :=
  vgraph (p:=fun t i => inputAt W (asN M i) (decode M (read M (L t) i)))
    hn.v (inputV _ (Num.norm (V.last _)) (vDecode (hx.up.rd (V.last _))))

theorem replay_read (W : Word M) (x : M.obj) (hi : i < n) :
    read M (replay W n x) i.v = inputAt W i (decode M (read M x i.v)) := by
  rw [replay,rd_graph (inputV _ (Num.norm (V.root M))
    (vDecode ((V.const _).rd (V.root M)))) hi,asN_v]

theorem replay_at (h : n ≤ W.n) (x : M.obj) : At W.w n (replay W n x) := by
  refine ⟨maps_graph (inputV _ (Num.norm (V.root M))
    (vDecode ((V.const _).rd (V.root M)))) ?_,?_⟩
  · intro j hj
    let i : N M := ⟨j,(omega M).closed (zf M) n.ok _ hj⟩
    have a := tll (show i < n from hj) h
    rw [show asN M j = i from asN_v i]
    exact (W.valid i a).1 _ (input_mem a _)
  · intro i hi
    rw [replay_read W _ hi]
    exact input_mem (tll hi h) _

theorem replay_empty (W : Word M) (x : M.obj) : replay W 0 x = M.empty :=
  tup_ext W.w (replay_at (zle W.n) x) (empty_at W.w) (fun i hi => (lt0 i hi).elim)

theorem replay_child (hi : i < W.n) (hx : MapTo x i.v (bits M))
    (hy : Child y x i.v r (bits M)) :
    replay W (S i) y = snoc i (replay W i x) (inputAt W i (decode M r)) := by
  obtain ⟨j,s,g,t,e⟩ := hy
  rw [succ_eq M s] at g
  apply tup_ext W.w (replay_at (Sle.mpr hi) _) (extend W.w (replay_at (le_of_lt hi) _)
    (W.valid i hi).1 (input_mem hi _))
  intro k hk
  rw [replay_read W _ hk]
  rcases ltS.mp hk with rfl|l
  · rw [snoc_last,get_read g.1 e]
  · have p := read_at hx.1 (show M.mem k.v i.v from l)
    rw [snoc_read _ _ l,replay_read W _ l,get_read g.1 (get_iff.mpr (t _ (get_iff.mp p)))]

theorem replay_step (h : n ≤ W.n) (l : i < n) (x : M.obj) (B : M.obj) :
    Holds W.w n B i (replay W i x) ↔
    if M.mem i.v W.tags then
      Fair M (fun z => Holds W.w n B (S i) (snoc i (replay W i x) (inputAt W i z)))
    else
      IU882.Comeager M (fun z => Holds W.w n B (S i) (snoc i (replay W i x) (inputAt W i z))) := by
  have a := tll l h
  have ok := valid_le W.valid h
  rw [step W.w ok l (replay_at (le_of_lt a) _)]
  have d := holdsD W.w (Num.const n) (V.const B) (Num.const (S i))
    (snocV (Num.const i) (V.const (replay W i x)) (V.root M))
  by_cases t : M.mem i.v W.tags
  · simp only [inputAt,ite_eq_left t,Word.rows]
    exact coins_event ok l (W.random i a t) d
  · simp only [inputAt,ite_eq_right t]
    exact cat_event (W.category i a t) d

end IU891.Timed
