import Registers824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824
universe u
namespace Address
variable {M : Sets.{u}} (h : ZF M)
include h

theorem not_lt {x y : M.obj} (hx : nat M x) (e : M.mem x y) : ¬ M.mem y x :=
  fun f => h.no_loop x ((ZF.downward h.omega_ord hx).1 _ f _ e)

theorem lt_trans {x y z : M.obj} (hz : nat M z) (e : M.mem x y) (f : M.mem y z) :
    M.mem x z := (ZF.downward h.omega_ord hz).1 y f x e

theorem max_witness {i j : M.obj} (hi : nat M i) (hj : nat M j) :
    ∃ m, MaxAt M i j m := by
  rcases h.omega_ord.2.2 i j hi hj with e|e|e
  · exact ⟨i,.inl ⟨rfl,.inl e⟩⟩
  · exact ⟨j,.inr ⟨rfl,e⟩⟩
  · exact ⟨i,.inl ⟨rfl,.inr e⟩⟩

theorem max_unique {a b x y : M.obj} (ha : nat M a)
    (e : MaxAt M a b x) (f : MaxAt M a b y) : x = y := by
  have t : M.mem a b → ¬ M.mem b a := not_lt h ha
  unfold MaxAt at *
  grind

theorem raw {i j a b c d : M.obj} (hi : nat M i) (ha : nat M a) (hb : nat M b)
    (e : MaxAt M a b c) (f : MaxAt M i j d) :
    before M i j a b ↔ M.mem c d ∨ c = d ∧ (M.mem a i ∨ a = i ∧ M.mem b j) := by
  constructor
  · rintro ⟨_,_,x,y,hx,hy,q⟩
    rw [max_unique h ha hx e,max_unique h hi hy f] at q
    exact q
  · exact fun q => ⟨ha,hb,c,d,e,f,q⟩

theorem row {i j a b : M.obj} (hi : nat M i) (ha : nat M a) (hb : nat M b)
    (ij : i = j ∨ M.mem j i) :
    before M i j a b ↔ (M.mem a i ∧ (b = i ∨ M.mem b i)) ∨ a = i ∧ M.mem b j := by
  have u : MaxAt M i j i := .inl ⟨rfl,ij⟩
  have l := max_witness h ha hb
  obtain ⟨m,e⟩ := l
  rw [raw h hi ha hb e u]
  have t₁ : M.mem b a → M.mem a i → M.mem b i := lt_trans h hi
  have t₂ : M.mem a b → M.mem b i → M.mem a i := lt_trans h hi
  have t₃ : M.mem b j → M.mem j i → M.mem b i := lt_trans h hi
  have n : M.mem a b → ¬ M.mem b a := not_lt h ha
  have z := h.no_loop i
  unfold MaxAt at e
  grind

theorem col {i j a b : M.obj} (hi : nat M i) (hj : nat M j) (ha : nat M a) (hb : nat M b)
    (ij : M.mem i j) :
    before M i j a b ↔ (M.mem a j ∧ M.mem b j) ∨ (M.mem a i ∧ b = j) := by
  have u : MaxAt M i j j := .inr ⟨rfl,ij⟩
  obtain ⟨m,e⟩ := max_witness h ha hb
  rw [raw h hi ha hb e u]
  have t₁ : M.mem b a → M.mem a j → M.mem b j := lt_trans h hj
  have t₂ : M.mem a b → M.mem b j → M.mem a j := lt_trans h hj
  have t₃ : M.mem a i → M.mem a j := fun p => lt_trans h hj p ij
  have z := h.no_loop j
  unfold MaxAt at e
  grind

theorem diagonal {i a b : M.obj} (hi : nat M i) (ha : nat M a) (hb : nat M b) :
    before M M.empty (M.succ i) a b ↔
    before M i i a b ∨ (a = i ∧ b = i) := by
  have z := h.zero_nat
  rw [col h z (h.succ_nat hi) ha hb (h.zero_le hi),row h hi ha hb (.inl rfl),
    h.succ_iff,h.succ_iff]
  have n := h.empty_spec a
  grind

theorem next {i j : M.obj} (hi : nat M i) (hj : nat M j) :
    ∃ x y, nat M x ∧ nat M y ∧ ∀ a b, nat M a → nat M b →
      (before M x y a b ↔ before M i j a b ∨ a = i ∧ b = j) := by
  rcases h.omega_ord.2.2 _ _ hi hj with rfl | e | e
  · exact ⟨_,_,h.zero_nat,h.succ_nat hi, fun _ _ => diagonal h hi⟩
  · rcases (h.succ_iff ..).mp ((h.step_le hj hi).mpr e) with eq | lt
    · refine ⟨j,M.empty,hj,h.zero_nat,?_⟩
      intro a b ha hb
      rw [col h hi hj ha hb e,row h hj ha hb ((h.succ_iff ..).mp (h.zero_le hj) |>.imp Eq.symm id)]
      have u : M.mem a j ↔ a = i ∨ M.mem a i := by rw [← eq,h.succ_iff]
      have n := h.empty_spec b
      grind
    · refine ⟨_,_,h.succ_nat hi,hj,?_⟩
      intro a b ha hb
      rw [col h (h.succ_nat hi) hj ha hb lt,col h hi hj ha hb e,h.succ_iff]
      grind
  · refine ⟨_,_,hi,h.succ_nat hj,?_⟩
    intro a b ha hb
    have le := ((h.succ_iff ..).mp ((h.step_le hi hj).mpr e)).imp Eq.symm id
    rw [row h hi ha hb le,row h hi ha hb (.inr e),h.succ_iff]
    grind

theorem empty_start : idx M M.empty M.empty M.empty := by
  have s : segment M M.empty M.empty M.empty := by
    intro t
    constructor
    · exact fun u => False.elim (h.empty_spec _ u)
    · rintro ⟨a,b,_,ab⟩
      have q := (row h h.zero_nat ab.1 ab.2.1 (.inl rfl)).mp ab
      exact q.elim (fun x => False.elim (h.empty_spec _ x.1))
        (fun x => False.elim (h.empty_spec _ x.2))
  apply (idx_segment h s).mpr
  refine ⟨h.zero_nat,h.zero_nat,h.zero_nat,M.empty,?_,?_,?_⟩
  · exact ⟨fun _ u => False.elim (h.empty_spec _ u),fun _ u => False.elim (h.empty_spec _ u)⟩
  · exact fun _ _ u => False.elim (h.empty_spec _ u)
  · exact fun _ u => False.elim (h.empty_spec _ u)

theorem irreflexive {i j : M.obj} (hi : nat M i) (hj : nat M j) : ¬ before M i j i j := by
  obtain ⟨m,e⟩ := max_witness h hi hj
  rw [raw h hi hi hj e e]
  have n := h.no_loop m
  have n' := h.no_loop i
  have n'' := h.no_loop j
  grind

theorem extend {k S a : M.obj} (e : M.Equinum k S) (na : ¬ M.mem a S) :
    M.Equinum (M.succ k) (M.sUnion (M.pair S (M.singleton a))) := by
  obtain ⟨g,m,inj,sur⟩ := e
  let T := M.sUnion (M.pair S (M.singleton a))
  let f := M.sUnion (M.pair g (M.singleton (M.ordered k a)))
  have sub : M.sub S T := fun _ t => (h.add_iff ..).mpr (.inl t)
  have e' : ∀ x y, M.atPair f x y ↔ M.atPair g x y ∨ x = k ∧ y = a := by
    intro x y
    unfold Sets.atPair f
    rw [h.add_iff]
    exact or_congr_right  ⟨h.ordered_inj,fun ⟨r,s⟩ => by rw [r,s]⟩
  have m' : M.Map f (M.succ k) T := by
    apply (h.map_via_cells ..).mpr
    constructor
    · intro t ht
      rcases (h.add_iff ..).mp ht with r | rfl
      · obtain ⟨x,y,hx,hy,rfl⟩ := ZF.range_of_map m r
        exact ⟨x,y,(h.succ_iff ..).mpr (.inr hx),sub _ hy,rfl⟩
      · exact ⟨k,a,(h.succ_iff ..).mpr (.inl rfl),(h.add_iff ..).mpr (.inr rfl),rfl⟩
    · intro x hx
      rcases (h.succ_iff ..).mp hx with eq | lt
      · subst x
        refine ⟨a,(e' _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
        intro z fz
        rcases (e' _ _).mp fz with p | p
        · exact False.elim (h.no_loop k (h.fmap m p).1)
        · exact p.2
      · refine ⟨_,(e' _ _).mpr (.inl (m.2 x lt).2),?_⟩
        intro z fz
        rcases (e' _ _).mp fz with p | ⟨rfl,_⟩
        · exact (h.fmap m p).2.symm
        · exact False.elim (h.no_loop _ lt)
  have old : ∀ x, M.mem x k → M.app f x = M.app g x :=
    fun x hx => (h.fmap m' ((e' _ _).mpr (.inl (m.2 x hx).2))).2
  have new := (h.fmap m' ((e' k a).mpr (.inr ⟨rfl,rfl⟩))).2
  refine ⟨f,m',?_,?_⟩
  · intro x y hx hy eq
    rcases (h.succ_iff ..).mp hx with ex | lx <;> rcases (h.succ_iff ..).mp hy with ey | ly
    · exact ex.trans ey.symm
    · rw [ex,new,old _ ly] at eq
      exact False.elim (na (eq.symm ▸ (m.2 _ ly).1))
    · rw [ey,new,old _ lx] at eq
      exact False.elim (na (eq ▸ (m.2 _ lx).1))
    · rw [old _ lx,old _ ly] at eq
      exact inj x y lx ly eq
  · intro y hy
    rcases (h.add_iff ..).mp hy with hy | rfl
    · obtain ⟨x,hx,rfl⟩ := sur _ hy
      exact ⟨x,(h.succ_iff ..).mpr (.inr hx),old _ hx⟩
    · exact ⟨k,(h.succ_iff ..).mpr (.inl rfl),new⟩

theorem advance {i j k x y : M.obj} (ind : idx M i j k) (hx : nat M x) (hy : nat M y)
    (st : ∀ a b, nat M a → nat M b →
      (before M x y a b ↔ before M i j a b ∨ a = i ∧ b = j)) :
    idx M x y (M.succ k) := by
  obtain ⟨S,hs⟩ := h.segment_exists i j
  obtain ⟨hi,hj,_,eq⟩ := (idx_segment h hs).mp ind
  have nu : ¬ M.mem (M.ordered i j) S := by
    intro p
    obtain ⟨a,b,e,q⟩ := (hs _).mp p
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact irreflexive h hi hj q
  have s' : segment M x y (M.sUnion (M.pair S (M.singleton (M.ordered i j)))) := by
    intro t
    rw [h.add_iff,hs]
    constructor
    · rintro (⟨a,b,rfl,p⟩ | rfl)
      · exact ⟨a,b,rfl,(st _ _ p.1 p.2.1).mpr (.inl p)⟩
      · exact ⟨i,j,rfl,(st _ _ hi hj).mpr (.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨a,b,rfl,p⟩
      rcases (st _ _ p.1 p.2.1).mp p with q | ⟨rfl,rfl⟩
      · exact .inl ⟨a,b,rfl,q⟩
      · exact .inr rfl
  exact (idx_segment h s').mpr ⟨hx,hy,h.succ_nat ind.2.2.1,extend h eq nu⟩

theorem address : ∀ k, nat M k → ∃ i j, idx M i j k := by
  open Syntax in
    refine h.omega_induction _ (someQ (someQ (index 3 1 0 2))) (fun _ => M.omega)
      ?_ ⟨_,_,empty_start h⟩ ?_
    · intro k
      rw [some_ok]
      apply exists_congr
      intro a
      rw [some_ok]
      apply exists_congr
      intro b
      exact index_ok h _ 3 1 0 2 rfl
    · rintro k _ ⟨i,j,ind⟩
      obtain ⟨x,y,hx,hy,st⟩ := next h ind.1 ind.2.1
      exact ⟨x,y,advance h ind hx hy st⟩
end Address
end Brief824
