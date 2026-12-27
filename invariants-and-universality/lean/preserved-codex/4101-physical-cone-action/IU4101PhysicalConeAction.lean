import IU4101SubtreeWordSwap

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101RawPayload
open IU4101PhysicalTopology IU4101LimitLocation IU4101FrozenAncestors IU4101SubtreeWordSwap IU4101PhysicalChildFiber
open IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalConeAction
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def selectedDepth (L u i : M.obj) := pick 0 (fun n : N M => IU4102.rel L u n.v i)

theorem depth_rel_code (L u : M.obj) {i : Γ → M.obj} {n : Γ → N M}
    (di : V A i) (dn : Num A n) :
    IU823FO.D A (fun t => IU4102.rel L u (n t).v (i t)) := by
  apply IU823FO.D.ex
  let f := V.last A
  exact ((((V.const u).ord f).mem (V.const L)).congr
    (fun _ => (val_iff _ _ _).symm)).and
    ((((dn.up.v).ord di.up).mem f).congr (fun _ => (val_iff _ _ _).symm))

theorem selected_depth_code (L u : M.obj) {i : Γ → M.obj} (di : V A i) :
    Num A (fun t => selectedDepth L u (i t)) :=
  Num.pick (depth_rel_code L u di.up (Num.norm (V.last A)))

theorem selected_depth_read {a L W u i : M.obj} (trees : AddressTrees M.omega a L W)
    (ua : M.mem u a) {n : N M} (atN : IU4102.rel L u n.v i) : selectedDepth L u i = n := by
  unfold selectedDepth
  exact pick_spec (p:=fun j : N M => IU4102.rel L u j.v i) atN (fun j h =>
    N.ext (trees.spaced.noOverlap u u j.v n.v i ua ua h atN).2)

def slotWord (W i : M.obj) (k : N M) :=
  pick M.empty (fun p => M.atPair (wordBank W i) p k.v)

theorem slot_word_code (W : M.obj) {i : Γ → M.obj} {k : Γ → N M} (di : V A i) (dk : Num A k) :
    V A (fun t => slotWord W (i t) (k t)) :=
  V.pick (V.const M.empty) (((V.last A).ord dk.up.v).mem (word_bank_code W di).up)

def slotSwap (L W u parent : M.obj) (n x y : N M) (i : M.obj) (k : N M) :=
  if ∃ d : N M, IU4102.rel L u d.v i then
    asN M (read M (wordBank W i)
      (swapWord parent (slotWord W i k) n x y (S (selectedDepth L u i))))
  else k

theorem slot_swap_code (L W u parent : M.obj) (n x y : N M) {i : Γ → M.obj} {k : Γ → N M}
    (di : V A i) (dk : Num A k) :
    Num A (fun t => slotSwap L W u parent n x y (i t) (k t)) :=
  Num.cond (IU823FO.D.exN (depth_rel_code L u di.up (Num.norm (V.last A))))
    (Num.norm ((word_bank_code W di).rd (swap_word_code (V.const parent) (slot_word_code W di dk)
      (Num.const n) (Num.const x) (Num.const y) (selected_depth_code L u di).s))) dk

theorem slot_word_read {a L W u i : M.obj} (trees : AddressTrees M.omega a L W)
    (ua : M.mem u a) {d : N M} (atD : IU4102.rel L u d.v i) (k : N M) :
    IU4103.maps (slotWord W i k) (S d).v M.omega ∧ IU4102.val (wordBank W i) (slotWord W i k) k.v := by
  obtain ⟨b,ib,gb,on,ib₁⟩ := trees.words.slots u d.v i (S d).v ua atD (original_succ d)
  have be := word_bank_read trees.words ib
  obtain ⟨p,pk⟩ := on k.v k.ok
  have value : slotWord W i k = p := by
    unfold slotWord
    rw [be]
    exact pick_spec ((val_iff _ _ _).mp pk) (fun v h => ib₁ v p k.v ((val_iff _ _ _).mpr h) pk)
  rw [value,be]
  exact ⟨(IU4103.typed gb pk).1,pk⟩

theorem slot_swap_word {a L W u i : M.obj} (trees : AddressTrees M.omega a L W)
    (ua : M.mem u a) {d : N M} (atD : IU4102.rel L u d.v i)
    (parent : M.obj) (n x y k : N M) :
    IU4102.val (wordBank W i) (swapWord parent (slotWord W i k) n x y (S d))
      (slotSwap L W u parent n x y i k).v := by
  obtain ⟨b,ib,gb,_,_⟩ := trees.words.slots u d.v i (S d).v ua atD (original_succ d)
  let p := swapWord parent (slotWord W i k) n x y (S d)
  have gp := (swap_word_read (slot_word_read trees ua atD k).1 parent n x y).1
  have eb := word_bank_read trees.words ib
  have valP := legal_read_old gb gp
  let v : N M := ⟨read M b p,(IU4103.typed gb valP).2⟩
  rw [slotSwap,ite_eq_left ⟨d,atD⟩,selected_depth_read trees ua atD,eb]
  change IU4102.val b p (asN M v.v).v
  rwa [asN_v]

theorem slot_swap_involution (H : IU4102.ZF M.obj) {a L W u : M.obj}
    (trees : AddressTrees M.omega a L W) (ua : M.mem u a)
    (parent : M.obj) (n x y : N M) (i : M.obj) (k : N M) :
    slotSwap L W u parent n x y i (slotSwap L W u parent n x y i k) = k := by
  by_cases e : ∃ d : N M, IU4102.rel L u d.v i
  · obtain ⟨d,atD⟩ := e
    obtain ⟨b,ib,gb,_,ii⟩ := trees.words.slots u d.v i (S d).v ua atD (original_succ d)
    have be := word_bank_read trees.words ib
    let l := slotSwap L W u parent n x y i k
    have v₁ := slot_swap_word trees ua atD parent n x y k
    have w₁ := (slot_word_read trees ua atD l).2
    rw [be] at v₁ w₁
    have e₁ := ii _ _ _ w₁ v₁
    have v₂ := slot_swap_word trees ua atD parent n x y l
    rw [e₁,swap_involution H (slot_word_read trees ua atD k).1,be] at v₂
    have base := (slot_word_read trees ua atD k).2
    rw [be] at base
    exact N.ext (IU4103.unique gb v₂ base)
  · simp only [slotSwap,e,ite_false]

theorem parent_forward (H : IU4102.ZF M.obj) {a L W u : M.obj}
    (trees : AddressTrees M.omega a L W) (ua : M.mem u a)
    (parent : M.obj) (n x y : N M) {i j : M.obj} {k l : N M}
    (p : PhysicalParent M.omega a L W i k.v j l.v) :
    PhysicalParent M.omega a L W i (slotSwap L W u parent n x y i k).v
      j (slotSwap L W u parent n x y j l).v := by
  obtain ⟨d,e,w,v,b,c,⟨t,ta,dw,ew,ed,dt,et⟩,ib,bwk,past,jc,cvl⟩ := p
  let D₀ : N M := ⟨d,dw⟩
  let E₀ : N M := ⟨e,ew⟩
  have sd : S E₀ = D₀ := N.ext (IU4103.succEq H (original_succ E₀) ed)
  by_cases same : t = u
  · subst t
    obtain ⟨bb,ibb,gb,_,ii⟩ := trees.words.slots u d i (S D₀).v ua dt (original_succ D₀)
    obtain ⟨cc,jcc,gc,_,ij⟩ := trees.words.slots u e j (S E₀).v ua et (original_succ E₀)
    have be := word_bank_read trees.words ib
    have ce := word_bank_read trees.words jc
    have bEq := trees.words.distinct _ _ _ ib ibb
    have cEq := trees.words.distinct _ _ _ jc jcc
    subst bb; subst cc
    have p₁ := (slot_word_read trees ua (d:=D₀) dt k).2
    have p₂ := (slot_word_read trees ua (d:=E₀) et l).2
    rw [be] at p₁
    rw [ce] at p₂
    have ee := ii _ _ _ p₁ bwk
    have ff := ij _ _ _ p₂ cvl
    have aa := slot_swap_word trees ua (d:=D₀) dt parent n x y k
    have ab := slot_swap_word trees ua (d:=E₀) et parent n x y l
    rw [ee,be] at aa
    rw [ff,ce] at ab
    have p' : IU4103.past (swapWord parent w n x y (S D₀)) (S E₀).v
        (swapWord parent v n x y (S E₀)) := by
      apply swaps_preserve_prefix H (IU4103.typed gb bwk).1
      · rw [sd]
        exact le_of_lt (next _)
      · rw [sd]
        exact past
    refine ⟨d,e,_,_,b,c,⟨u,ua,dw,ew,ed,dt,et⟩,ib,aa,?_,jc,ab⟩
    exact Eq.mp (congrArg (fun q : M.obj => IU4103.past (swapWord parent w n x y (S D₀)) q
      (swapWord parent v n x y (S E₀))) (congrArg N.v sd)) p'
  · have ni : ¬ ∃ h : N M, IU4102.rel L u h.v i := fun ⟨h,ui⟩ =>
      same (trees.spaced.noOverlap t u d h.v i ta ua dt ui).1
    have nj : ¬ ∃ h : N M, IU4102.rel L u h.v j := fun ⟨h,uj⟩ =>
      same (trees.spaced.noOverlap t u e h.v j ta ua et uj).1
    rw [slotSwap,ite_eq_right ni,slotSwap,ite_eq_right nj]
    exact ⟨d,e,w,v,b,c,⟨t,ta,dw,ew,ed,dt,et⟩,ib,bwk,past,jc,cvl⟩


def swapRow (L W u parent : M.obj) (n x y : N M) (i : M.obj) :=
  graphSet M.omega (fun k => (slotSwap L W u parent n x y i (asN M k)).v)

theorem swap_row_code (L W u parent : M.obj) (n x y : N M) {i : Γ → M.obj}
    (di : V A i) : V A (fun t => swapRow L W u parent n x y (i t)) :=
  graphSet_code (V.const _) (slot_swap_code L W u parent n x y di.up
    (Num.norm (V.last A))).v

def actionGraph (a L W u parent : M.obj) (n x y : N M) :=
  graphSet a (swapRow L W u parent n x y)

theorem actual_subtree_swap (H : IU4102.ZF M.obj) {a L W u : M.obj}
    (trees : AddressTrees M.omega a L W) (ua : M.mem u a)
    (parent : M.obj) (n x y : N M) :
    let U := actionGraph a L W u parent n x y
    TreeAction M.omega a L W U ∧
    ∀ i, M.mem i a → ∀ k l : N M,
      IU4102.rel U i k.v l.v ↔ slotSwap L W u parent n x y i k = l := by
  let U := actionGraph a L W u parent n x y
  have rows (i : M.obj) : SlotPermutation M.omega (swapRow L W u parent n x y i) ∧
      ∀ k l : N M, IU4102.val (swapRow L W u parent n x y i) k.v l.v ↔
        slotSwap L W u parent n x y i k = l := by
    obtain ⟨g,ev⟩ := built_graph M.omega (P:=IU4102.el M.omega)
      (slot_swap_code L W u parent n x y (V.const i) (Num.norm (V.root M))).v
      (fun k _ => (slotSwap L W u parent n x y i (asN M k)).ok)
    have tests (k l : N M) : IU4102.val (swapRow L W u parent n x y i) k.v l.v ↔
        slotSwap L W u parent n x y i k = l := by
      rw [swapRow,ev,asN_v,and_iff_right k.ok]
      exact ⟨fun e => N.ext e.symm,fun e => congrArg N.v e.symm⟩
    refine ⟨⟨g,?_,?_⟩,tests⟩
    · intro k l j h h'
      let kk : N M := ⟨k,(IU4103.typed g h).1⟩
      let ll : N M := ⟨l,(IU4103.typed g h').1⟩
      let jj : N M := ⟨j,(IU4103.typed g h).2⟩
      have same := congrArg (slotSwap L W u parent n x y i)
        (((tests kk jj).mp h).trans ((tests ll jj).mp h').symm)
      rw [slot_swap_involution H trees ua,slot_swap_involution H trees ua] at same
      exact congrArg N.v same
    · intro k kw
      let i₀ : N M := ⟨k,kw⟩
      exact ⟨(slotSwap L W u parent n x y i i₀).v,
        (tests _ _).mpr (slot_swap_involution H trees ua parent n x y i i₀)⟩
  obtain ⟨g,ev⟩ := built_graph a (swap_row_code L W u parent n x y (V.root M)) (fun i _ => (rows i).1)
  have laws (i : M.obj) (ia : M.mem i a) (k l : N M) :
      IU4102.rel U i k.v l.v ↔ slotSwap L W u parent n x y i k = l := by
    constructor
    · rintro ⟨τ,iτ,kl⟩
      have eq := ((ev i τ).mp iτ).2
      exact ((rows i).2 _ _).mp (eq ▸ kl)
    · intro e
      exact ⟨_,(ev _ _).mpr ⟨ia,rfl⟩,((rows i).2 _ _).mpr e⟩
  let sb : SlotBank M.omega a U := ⟨g⟩
  refine ⟨⟨sb,?_⟩,laws⟩
  intro i j k l m o kl mo
  obtain ⟨ia,kw,lw⟩ := sb.types kl
  obtain ⟨ja,mw,ow⟩ := sb.types mo
  let ki : N M := ⟨k,kw⟩
  let li : N M := ⟨l,lw⟩
  let mj : N M := ⟨m,mw⟩
  let oj : N M := ⟨o,ow⟩
  have e := (laws i ia ki li).mp kl
  have e' := (laws j ja mj oj).mp mo
  constructor
  · intro p
    have h := parent_forward H trees ua parent n x y (k:=ki) (l:=mj) p
    rwa [e,e'] at h
  · intro p
    have h := parent_forward H trees ua parent n x y (k:=li) (l:=oj) p
    rw [←e,←e',slot_swap_involution H trees ua,slot_swap_involution H trees ua] at h
    exact h


theorem swap_child_words (H : IU4102.ZF M.obj) {p : M.obj} {n : N M}
    (gp : IU4103.maps p n.v M.omega) (x y k : N M) :
    swapWord p (childWord p n k) n x y (S n) = childWord p n (flipDigit x y k) := by
  obtain ⟨g,past,rd⟩ := old_word_prefix gp k
  obtain ⟨g',past',rd'⟩ := old_word_prefix gp (flipDigit x y k)
  have e := IU4103.pastUnique H (initial_past g (le_of_lt (next _))) past
  obtain ⟨q,r⟩ := swap_word_read g p n x y
  apply IU4101TargetRows.old_graph_eq_read H q g'
  intro i hi
  rcases ((original_succ n) i).mp hi with iN|rfl
  · let j : N M := ⟨i,IU311Internal.bounded_nat n i iN⟩
    have jl : j < n := iN
    have ne : j ≠ n := ne_of_lt jl
    have ri := no_change_before g p n x y (i:=j) hi ne
    have pv := (val_iff _ _ _).mp (legal_read_old gp iN)
    exact ri.trans ((read_old g ((val_iff _ _ _).mpr ((past _).mp pv).1)).trans
      (read_old g' ((val_iff _ _ _).mpr ((past' _).mp pv).1)).symm)
  · rw [r n hi,transformed,e,ite_eq_left ⟨rfl,rfl⟩,rd,asN_v,rd']

theorem swap_moves_children (H : IU4102.ZF M.obj) {a L W u i p : M.obj}
    (trees : AddressTrees M.omega a L W) (ua : M.mem u a)
    {n : N M} (atN : IU4102.rel L u n.v i) (gp : IU4103.maps p n.v M.omega) (x y k : N M) :
    slotSwap L W u p n x y i (slotNumber W i p n k) = slotNumber W i p n (flipDigit x y k) := by
  obtain ⟨b,ib,gb,_,inj⟩ := trees.words.slots u n.v i (S n).v ua atN (original_succ n)
  have eb := word_bank_read trees.words ib
  have raw (j : N M) : IU4102.val (wordBank W i) (childWord p n j) (slotNumber W i p n j).v := by
    rw [slotNumber,eb]
    have h := legal_read_old gb (old_word_prefix gp j).1
    let k' : N M := ⟨read M b (childWord p n j),(IU4103.typed gb h).2⟩
    rw [show asN M k'.v = k' from asN_v k']
    exact h
  have r₁ := (slot_word_read trees ua atN (slotNumber W i p n k)).2
  have r₂ := raw k
  rw [eb] at r₁ r₂
  have ee := inj _ _ _ r₁ r₂
  have hh := slot_swap_word trees ua atN p n x y (slotNumber W i p n k)
  rw [ee,swap_child_words H gp,eb] at hh
  have others := raw (flipDigit x y k)
  rw [eb] at others
  exact N.ext (IU4103.unique gb hh others)

end IU4101PhysicalConeAction
