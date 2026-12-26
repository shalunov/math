import IU892SameModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
universe u
section
open IU823FO
variable {M : Model.{u}}
def row (c : M.obj) (P : M.obj → Prop) :=
  pick M.empty (fun a => ∀ x, M.mem x a ↔ M.mem x c ∧ P x)

theorem row_spec (c : M.obj) {P : M.obj → Prop} (hp : D (base M) P) (x : M.obj) :
    M.mem x (row (M:=M) c P) ↔ M.mem x c ∧ P x := by
  obtain ⟨a,e⟩ := sep c hp
  unfold row
  rw [pick_spec (p:=fun a => ∀ x, M.mem x a ↔ M.mem x c ∧ P x)
    e (fun b g => M.ext b a (fun y => (g y).trans (e y).symm))]
  exact e x

def Family (M : Model.{u}) (P : N M → M.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} {x : Γ → M.obj}, Num A n → V A x →
    D A (fun t => P (n t) (x t))

theorem Family.fix {P : N M → M.obj → Prop} (h : Family M P) (n : N M) :
    D (base M) (P n) := h (Num.const n) (V.root _)

theorem Family.graph {P : N M → M.obj → Prop} (h : Family M P) (c : M.obj) :
    ∃ f, ∀ z, M.mem z f ↔ ∃ n : N M, z = M.ordered n.v (row (M:=M) c (P n)) := by
  let F (z : M.obj) := row (M:=M) c (P (asN M z))
  have d : V (base M) F := by
    apply V.spec (r:=fun z a => ∀ x, M.mem x a ↔ M.mem x c ∧ P (asN M z) x)
    · apply D.all
      let x := V.last (base M).up
      exact (x.mem (V.last (base M)).up).iff ((x.mem (V.const c)).and
        (h (Num.norm (V.root M).up.up) x))
    · intro z a
      have e := row_spec c (h.fix (asN M z))
      constructor
      · exact fun g => M.ext _ _ fun x => (g x).trans (e x).symm
      · rintro rfl; exact e
  obtain ⟨f,hf⟩ := replace M.omega ((V.root M).ord d)
  refine ⟨f,fun z => (hf z).trans ?_⟩
  constructor
  · rintro ⟨n,hn,rfl⟩
    let i : N M := ⟨n,hn⟩
    refine ⟨i,?_⟩
    change M.ordered i.v (row (M:=M) c (P (asN M i.v))) = _
    rw [asN_v]
  · rintro ⟨n,rfl⟩
    exact ⟨_,n.ok,by unfold F; rw [asN_v]⟩
end

open IU.SmallTests
open IU823FO (N asN)
variable {X : Type u} [L.Structure X] {w c : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

def Region (c : X) (P : X → Prop) (a : X) := ∀ x, x ∈ₘ a ↔ x ∈ₘ c ∧ P x

theorem row_graph {P : N B → X → Prop} (d : Family B P) (c : X) :
    ∃ f, Graph f w ∧ ∀ n : N B, ∀ a, Get f n.v a → Region c (P n) a := by
  obtain ⟨f,hf⟩ := d.graph c
  let F (n : N B) := row (M:=B) c (P n)
  have ev {i a : X} (h : Get f i a) : ∃ n : N B, i = n.v ∧ a = F n := by
    obtain ⟨n,e⟩ := (hf _).mp ((atPair Z hw _ _ _).mpr h)
    exact ⟨n,IU823FO.op_inj (M:=B) e⟩
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨n,rfl⟩ := (hf _).mp hz
    exact ⟨_,_,n.ok,ordered Z hw _ _⟩
  · intro i hi
    let n : N B := ⟨i,hi⟩
    exact ⟨F n,(atPair Z hw _ _ _).mp ((hf _).mpr ⟨n,rfl⟩)⟩
  · intro i a b ea eb
    obtain ⟨n,hi,rfl⟩ := ev ea
    obtain ⟨m,hj,rfl⟩ := ev eb
    exact congrArg F (IU823FO.N.ext (hi.symm.trans hj))
  · intro n a h
    obtain ⟨m,e,rfl⟩ := ev h
    obtain rfl := IU823FO.N.ext e
    exact row_spec c (d.fix _) 

theorem countable_rows {P : N B → X → Prop} (d : Family B P)
    (h : ∀ n a, Region c (P n) a → BorelSet a c w) :
    (∀ a, Region c (fun x => ∀ n, P n x) a → BorelSet a c w) ∧
    (∀ a, Region c (fun x => ∃ n, P n x) a → BorelSet a c w) := by
  obtain ⟨f,hf,r⟩ := row_graph Z hw d c
  have g (i a : X) (e : Get f i a) : BorelSet a c w :=
    h _ a (r ⟨i,hf.domain e⟩ a e)
  constructor
  · intro a ha
    refine meet_borel Z hf g (fun x => (ha x).trans (and_congr_right fun hx => ?_))
    constructor
    · exact fun t i b hi he => (r ⟨i,hi⟩ b he x).mpr ⟨hx,t _⟩
    · intro t n
      obtain ⟨b,hb⟩ := hf.2.1 _ n.ok
      exact ((r n b hb x).mp (t _ b n.ok hb)).2
  · intro a ha
    refine BorelSet.seq (fun x => (ha x).trans ?_) hf g
    constructor
    · rintro ⟨hx,n,t⟩
      obtain ⟨b,hb⟩ := hf.2.1 _ n.ok
      exact ⟨_,b,n.ok,hb,(r n b hb x).mpr ⟨hx,t⟩⟩
    · rintro ⟨i,b,hi,e,hx⟩
      obtain ⟨t,l⟩ := (r ⟨i,hi⟩ b e x).mp hx
      exact ⟨t,⟨i,hi⟩,l⟩
end IU892Transfer
