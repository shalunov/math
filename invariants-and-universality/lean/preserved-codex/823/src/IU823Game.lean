import IU823WordsFO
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

def word (p q : Fn M) := iter 0 (fun i w => put (put w (p i)) (lo (q i)))
def stream (p q : Fn M) (i : N M) := look (word p q (S i)) i
def input (p q : Fn M) := tape (stream p q)
def response (q : Fn M) (i : N M) := hi (q i)
def witness (q : Fn M) := tape (response q)
def bad (I : Real M → M.obj) (p q : Fn M) :=
  ∃ x : Real M, TLe (witness q) x ∧ ¬ M.mem (degree (input p q)) (I x)

variable {o a b : Fn M} {t u : Γ → Fn M} {n : Γ → N M}

theorem Num.word (h : FnV A t) (k : FnV A u) (d : Num A n) :
    Num A (fun x => IU823FO.word (t x) (u x) (n x)) := by
  obtain ⟨f,hf,rfl⟩ := h.repr
  obtain ⟨g,hg,rfl⟩ := k.repr
  unfold IU823FO.word; fw
theorem Num.history (h : FnV A t) (k : FnV A u) (d : Num A n) :
    Num A (fun x => IU823FO.history (t x) (u x) (n x)) := by
  obtain ⟨f,hf,rfl⟩ := h.repr
  obtain ⟨g,hg,rfl⟩ := k.repr
  unfold IU823FO.history; fw

theorem FnV.stream (h : FnV A t) (k : FnV A u) :
    FnV A (fun x => IU823FO.stream (t x) (u x)) :=
  (Num.word h.up k.up (Num.norm (V.last A)).s).look (Num.norm (V.last A))
theorem FnV.response (h : FnV A t) :
    FnV A (fun x => IU823FO.response (t x)) :=
  (h.up.call (Num.norm (V.last A))).hi
theorem Computes.word (h : Computes o a) (k : Computes o b) :
    Computes o (IU823FO.word a b) :=
  loop (s:=fun _ i w => IU823FO.put (IU823FO.put w (a i)) (lo (b i))) ident (kon 0)
    ((ident.right.right.put (h.ap ident.right.left)).put (k.ap ident.right.left).left)
theorem Computes.input (h : Computes o a) (k : Computes o b) :
    Computes o (bit (IU823FO.input a b)) := by
  have c : Computes o (stream a b) := ((h.word k).ap ident.succ).look ident
  exact c.bool.cong (fun i => (c.1.bit_tape i).symm)
theorem Computes.wit (h : Computes o a) : Computes o (bit (witness a)) :=
  h.right.bool.cong fun i => (Inside.bit_tape (a:=response a) h.right.1 i).symm

theorem Field.graph {I : Real M → M.obj} (h : Field I)
    {x : Γ → Real M} (u : RV A x) : V A (fun a => I (x a)) := by
  obtain ⟨s,e⟩ := h
  apply V.spec (r:=fun a z => M.atPair s (x a).v z)
  · exact (u.v.up.ord (V.last _)).mem (V.const _)
  intro a z
  rw [Sets.atPair,e]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨k,l⟩ := op_inj (M:=M) hr
    exact l.trans (congrArg I (Real.ext k).symm)
  · rintro rfl; exact ⟨_,rfl⟩
theorem D.bad {I : Real M → M.obj} (h : Field I) (p : FnV A t) (q : FnV A u) :
    D A (fun a => IU823FO.bad I (t a) (u a)) := by
  unfold IU823FO.bad
  apply D.exR
  have r := RV.view (V.last A)
  exact (D.TLe q.response.tape.up r).and
    (((V.degree (p.stream q).tape.up).mem (h.graph r)).neg)

def Allow (I : Real M → M.obj) (z : M.obj) :=
  ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧ bad I (val M f) (val M g)

theorem game_set {I : Real M → M.obj} (h : Field I) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ bad I p q) := by
  let B := M.power (M.power (M.power M.omega))
  have d : D (base M) (Allow I) := by
    unfold Allow
    repeat' first | with_reducible apply D.bad h | fo6
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,hp,hq,rfl⟩,hz⟩
    obtain ⟨f,g,eq,hf,hg,b⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [hp.fun_eq,hq.fun_eq] at b
  · intro b
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    refine ⟨_,⟨_,_,hf,hg,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [hf.fun_eq],
      by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩
    apply (M.power_spec _ _).mpr
    intro x hx
    have fB : M.mem f B := graph_bound hf
    have gB : M.mem g B := graph_bound hg
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption
end IU823FO
