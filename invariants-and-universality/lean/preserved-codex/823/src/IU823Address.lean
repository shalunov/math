import IU823Interpret
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
namespace Address
variable {a b c d : Fn M} {n m : N M} {x y : M.obj} {turn : Prop}

def Seg (a : Fn M) (n : N M) (z : M.obj) :=
  ∀ w, M.mem w z ↔ ∃ i, i < n ∧ w = M.ordered i.v (a i).v

theorem exists_seg (h : Inside a) (n : N M) : ∃ z, Seg a n z := by
  obtain ⟨F,g⟩ := h
  obtain ⟨z,e⟩ := sep F (p:=fun w => ∃ i, i < n ∧ w = M.ordered i.v (a i).v)
    (by rw [← g.fun_eq]; fg)
  exact ⟨z,fun w => (e w).trans ⟨And.right,fun ⟨i,l,t⟩ =>
    ⟨(g _).mpr ⟨_,t⟩,i,l,t⟩⟩⟩

theorem Seg.get (h : Seg a n x) {i : N M} (l : i < n) :
    val M x i = a i := by
  have e : read M x i.v = (a i).v := by
    apply pick_spec (p:=M.atPair x i.v) ((h _).mpr ⟨i,l,rfl⟩)
    intro z hz
    obtain ⟨j,_,d⟩ := (h _).mp hz
    obtain ⟨u,v⟩ := op_inj (M:=M) d
    obtain rfl := N.ext u
    exact v
  rw [val,e,asN_v]

theorem Seg.agree (h : Seg a n x) (k : Seg b n y) (e : ∀ i, i < n → a i = b i) :
    x = y := by
  apply M.ext; intro z; rw [h,k]
  exact exists_congr fun i => and_congr_right fun hi => by rw [e _ hi]
theorem Seg.length (h : Seg a n x) (k : Seg b m x) : n = m := by
  have aux {f g : Fn M} {u v : N M} (d : Seg f u x) (e : Seg g v x) : u ≤ v := by
    apply (total _ _).resolve_right
    intro l
    obtain ⟨j,hj,t⟩ := (e _).mp ((d _).mpr ⟨v,l,rfl⟩)
    obtain rfl := N.ext (op_inj (M:=M) t).1
    exact ir _ hj
  exact anti (aux h k) (aux k h)

-- An internal finite function is already a prefix of an internal play.
theorem extend {z : M.obj} (h : Machine.Program M n z) :
    Inside (val M z) ∧ Seg (val M z) n z := by
  refine ⟨fnVal _ _,fun w => ?_⟩
  have e (i) (l : i < n) : M.atPair z i.v (val M z i).v ∧
      ∀ x, M.atPair z i.v x → x = (val M z i).v := by
    obtain ⟨j,hj,k⟩ := h.2 i l
    have d : read M z i.v = j.v := pick_spec (p:=M.atPair z i.v) hj k
    rw [val,d,asN_v]
    exact ⟨hj,k⟩
  constructor
  · intro hw
    obtain ⟨i,j,l,rfl⟩ := h.1 _ hw
    exact ⟨i,l,congrArg (M.ordered i.v) ((e _ l).2 _ hw)⟩
  · rintro ⟨i,l,rfl⟩; exact (e _ l).1

def key (turn : Prop) (a b : Fn M) (n : N M) :=
  if turn then cp n (history a b n) else cp (cp n (history a b n)) (a n)
def tuple (turn : Prop) (p q : M.obj) (i : N M) :=
  if turn then M.ordered p q else M.ordered (M.ordered p q) i.v
def Raw (turn : Prop) (a b : Fn M) (n : N M) (z : M.obj) :=
  ∃ p q, Seg a n p ∧ Seg b n q ∧ z = tuple turn p q (a n)
def Link (M : Model.{u}) (turn : Prop) (j : N M) (z : M.obj) :=
  ∃ p q n, j = key turn (val M p) (val M q) n ∧ Raw turn (val M p) (val M q) n z

theorem link (ha : Inside a) (hb : Inside b) (r : Raw turn a b n x) :
    Link M turn (key turn a b n) x := by
  obtain ⟨p,rfl⟩ := ha.repr
  obtain ⟨q,rfl⟩ := hb.repr
  exact ⟨_,_,_,rfl,r⟩

theorem raw_exists (ha : Inside a) (hb : Inside b) (turn : Prop) (n : N M) :
    ∃ x, Raw turn a b n x := by
  obtain ⟨p,hp⟩ := exists_seg ha n
  obtain ⟨q,hq⟩ := exists_seg hb n
  exact ⟨_,p,q,hp,hq,rfl⟩

theorem keys (ha : Inside a) (hb : Inside b) (hc : Inside c) (hd : Inside d)
    (r : Raw turn a b n x) (t : Raw turn c d m y) :
    key turn a b n = key turn c d m ↔ x = y := by
  obtain ⟨p,q,u,v,rfl⟩ := r
  obtain ⟨P,Q,w,z,rfl⟩ := t
  have aux : cp n (history a b n) = cp m (history c d m) ↔ p = P ∧ q = Q := by
    constructor
    · intro g
      obtain ⟨rfl,k⟩ := cp_inj g
      have l := (history_exact ha hb hc hd _).mp k
      exact ⟨u.agree w (fun i h => (l i h).1),v.agree z (fun i h => (l i h).2)⟩
    · rintro ⟨rfl,rfl⟩
      obtain rfl := u.length w
      congr 1
      apply (history_exact ha hb hc hd _).mpr
      intro i h
      exact ⟨(u.get h).symm.trans (w.get h),(v.get h).symm.trans (z.get h)⟩
  unfold key tuple; by_cases e : turn
  · simp only [ite_eq_left e,aux]
    exact ⟨by rintro ⟨rfl,rfl⟩; rfl,op_inj (M:=M)⟩
  simp only [ite_eq_right e]
  constructor
  · intro l
    obtain ⟨g,h⟩ := cp_inj l
    obtain ⟨rfl,rfl⟩ := aux.mp g
    rw [h]
  · intro l
    obtain ⟨g,h⟩ := op_inj (M:=M) l
    rw [aux.mpr (op_inj (M:=M) g),N.ext h]

theorem unique {i j : N M} (l : Link M turn i x) (k : Link M turn j y) : i = j ↔ x = y := by
  obtain ⟨a,b,n,rfl,r⟩ := l
  obtain ⟨p,q,m,rfl,t⟩ := k
  exact keys (fnVal _ _) (fnVal _ _) (fnVal _ _) (fnVal _ _) r t

theorem linkD (turn : Prop) (u : Num A i) (v : V A f) :
    D A (fun a => Link M turn (i a) (f a)) := by
  unfold Link Raw Seg key tuple
  by_cases h : turn
  · simp only [ite_eq_left h]; fpure
  · simp only [ite_eq_right h]; fpure

def unpack (M : Model.{u}) (turn : Prop) (i : N M) := pick M.empty (Link M turn i)

theorem unpackV (turn : Prop) (u : Num A i) : V A (fun a => unpack M turn (i a)) :=
  V.pick (r:=fun a z => Link M turn (i a) z) (V.const _) (linkD _ u.up (V.last _))
theorem Link.eq {i : N M} (h : Link M turn i x) : unpack M turn i = x :=
  pick_spec (p:=Link M turn i) h (fun _ k => (unique k h).mp rfl)

end Address
end IU823FO
