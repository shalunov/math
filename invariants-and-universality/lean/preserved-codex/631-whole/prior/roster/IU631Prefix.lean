import IU631Escape
import IU823Runs
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

def topSlot (p : N M) := cp (fst p) (cp (snd p) (thd p))

theorem usedBound {s p : N M} (h : Used p s) : s ≤ topSlot p := by
  unfold topSlot
  rcases h with rfl|rfl|rfl
  · exact cpL _ _
  · exact ll (cpL _ _) (cpR _ _)
  · exact ll (cpR _ _) (cpR _ _)

theorem cpBound {s p i n : N M} (hs : s ≤ p) (hi : i < n) : cp s i < cp p n :=
  cp_lt (llt (monoL _ hs) (strictR _ hi))

theorem bitIff (x y : Real M) (i : N M) :
    bit x i = bit y i ↔ (M.mem i.v x.v ↔ M.mem i.v y.v) := by
  unfold bit
  by_cases a : M.mem i.v x.v <;> by_cases b : M.mem i.v y.v <;>
    simp [a,b,nz,Ne.symm nz]

theorem tapeBit (w : N M) (i : N M) :
    bit (tape (look w)) i = bool (look w i) :=
  (show Inside (look w) from graph_exists (by fw)).bit_tape _

theorem bitNum (hx : RV A x) (hi : Num A i) :
    Num A (fun t => bit (x t) (i t)) := hx.bit.call hi

syntax "word1" : tactic
macro_rules
 | `(tactic| word1) => `(tactic| first
    | with_reducible apply bitNum | with_reducible apply Num.bool
    | with_reducible apply D.pre | with_reducible apply Num.look
    | with_reducible apply Num.cond | with_reducible apply FnV.tape
    | cat1)
macro "wordsM" : tactic => `(tactic| repeat' word1)

def Extends (w : N M) (x : Real M) :=
  ∀ i, i < lo w → bit x i = bool (look w i)

theorem extendsD (hi : Num A i) (hx : RV A x) :
    D A (fun t => Extends (i t) (x t)) := by
  unfold Extends
  wordsM
  exact hx.up

theorem agreesWord {p n : N M} (x : Real M) (h : Extends (tab (cp (topSlot p) n) (bit x)) (tape (look (tab (cp (topSlot p) n) (bit x))))) :
    Agree p n x (tape (look (tab (cp (topSlot p) n) (bit x)))) := by
  intro s hs i hi
  apply (bitIff _ _ _).mp
  have l := cpBound (usedBound hs) hi
  rw [h _ (by rwa [lo_tab]),look_tab (bitIn x) l,bit_bool]

theorem tabAgrees (p n : N M) (x : Real M) :
    Agree p n x (tape (look (tab (cp (topSlot p) n) (bit x)))) :=
  agreesWord x (fun _ _ => tapeBit _ _)

def Smaller (P : N M → Prop) (n : N M) := P n ∧ ∀ i, i < n → ¬ P i
def least (P : N M → Prop) := pick 0 (Smaller P)

theorem leastSpec {P : N M → Prop} (d : D (base M) (fun a => P (asN M a)))
    (e : ∃ i, P i) : P (least P) := by
  have ex : ∃ i, Smaller P i := by
    obtain ⟨i,hi⟩ := e
    obtain ⟨u,⟨h,k⟩,m⟩ := minMem (s:=M.omega)
      (((V.root M).mem (V.const M.omega)).and d) (fun _ t => t.1)
      ⟨i.v,i.ok,by rwa [asN_v]⟩
    let n : N M := ⟨u,h⟩
    have a : asN M u = n := asN_v n
    exact ⟨n,a ▸ k,fun j l b => m j.v l ⟨j.ok,by rwa [asN_v]⟩⟩
  obtain ⟨i,t⟩ := ex
  have unique (j) (h : Smaller P j) : j = i := by
    rcases total j i with (k|k)|k
    · exact k
    · exact (t.2 _ k h.1).elim
    · exact (h.2 _ k t.1).elim
  rw [least,pick_spec t unique]
  exact t.1

theorem leastNum {P : Γ → N M → Prop}
    (d : D A.up (fun t => P t.1 (asN M t.2))) :
    Num A (fun t => least (P t)) := by
  apply Num.pick (r:=fun t => Smaller (P t))
  apply d.and
  apply D.allN
  apply D.imp
  · fo
  apply D.neg
  apply D.pull (B:=A.up.up) (r:=fun t => (t.1.1,t.2)) d
  intro f hf
  rcases hf with rfl|⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨_,hv,rfl⟩,rfl⟩

end IU631FO
