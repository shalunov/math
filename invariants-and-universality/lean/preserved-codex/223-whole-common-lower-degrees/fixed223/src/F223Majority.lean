import F223Clopen
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}

def tally (m : N M) (P : N M → Prop) := count (fun i => i < m ∧ P i)

theorem tally_card {P : N M → Prop} (m : N M) (p : LocalPred M P) :
    IU821FO.Card (fun i => i < m ∧ P i) (tally m P) :=
  counted (fun i => (i.lt (Num.const _)).and (p i)) ⟨m,fun _ u => u.1⟩

theorem range_card (m : N M) : IU821FO.Card (fun i => i < m) m :=
  IU821FO.Lists.card (f:=fun i => i)
    ⟨fun _ _ _ _ => id,fun x => ⟨fun l => ⟨x,l,rfl⟩,fun ⟨_,l,e⟩ => e ▸ l⟩⟩
    (Computes.ident (o:=fun _ : N M => 0)).1

theorem tally_sum {P : N M → Prop} (m : N M) (p : LocalPred M P) :
    plus (tally m P) (tally m (fun i => ¬P i)) = m := by
  apply IU821FO.Card.eq _ (range_card m)
  apply (tally_card m p).add (tally_card (P:=fun i => ¬P i) m (fun i => (p i).neg))
    (fun _ h e => e.2 h.2)
  exact fun x => ⟨fun l => (em (P x)).elim (fun h => .inl ⟨l,h⟩) (fun h => .inr ⟨l,h⟩),
    fun t => t.elim And.left And.left⟩

theorem large_intersection {P R : N M → Prop} (p : LocalPred M P) (r : LocalPred M R)
    (h : n < tally (ev n) P) (u : n < tally (ev n) R) :
    ∃ i, i < ev n ∧ P i ∧ R i := by
  apply byContradiction
  intro e
  have a := (tally_card _ p).subset
    (tally_card (P:=fun i => ¬ R i) (ev n) (fun i => (r i).neg))
    (fun i z => ⟨z.1,fun w => e ⟨i,z.1,z.2,w⟩⟩)
  have k := tll (strictR n (tll h a))
    (monoL _ (show n ≤ tally (ev n) R from .inr u))
  rw [tally_sum _ r] at k
  exact ir (ev n) k

def Winner (n w : N M) := n < tally (ev n) (fun i => look w i = 0)

theorem winnerD {i : Γ → N M} (n : N M) (w : Num A i) :
    D A (fun a => Winner n (i a)) := by
  let j := Num.norm (V.last A)
  exact (Num.const n).lt (countD (P:=fun a b => b < ev n ∧ look (i a) b = 0)
    ((j.lt (Num.const _)).and ((w.up.look j).eq (Num.const _))))

def Ballot (n Q : N M) :=
  Cross (ev n) Q ∧ ∀ P, LocalPred M P → n < tally (ev n) P →
    ∃ q, q < lo Q ∧ ∀ a, a < ev n → Seat Q q a → P a

theorem majority (h : 0 < n) : ∃ Q, Ballot n Q := by
  let z := Cyl (tag 0) (ev n)
  have w : Winner n z := by
    have d : IU821FO.Card (fun i => i < ev n ∧ look z i = 0) (ev n) := by
      have e : (fun i => i < ev n ∧ look z i = 0) = (fun i => i < ev n) := by
        funext i; apply propext
        exact ⟨And.left,fun l => ⟨l,by
          rw [show z = tab (ev n) (bit (tag 0)) from rfl,look_tab (bitIn _) l,tag_bit,
            ite_eq_right (lt0 _)]⟩⟩
      rw [e]; exact range_card _
    unfold Winner tally
    rw [d.value]
    simpa only [p0,ev] using strictR n h
  let f := fun i => if Winner n i then i else z
  have d : Inside f := graph_exists
    (Num.cond (winnerD n (Num.norm (V.root M))) (Num.norm (V.root M)) (Num.const z))
  obtain ⟨L,b⟩ := (level_count (ev n)).bounded
  let Q := tab L f
  have large (q) (hq : q < lo Q) : n < tally (ev n) (Seat Q q) := by
    rw [show lo Q = L from lo_tab _ _] at hq
    change Winner n (look (tab L f) q)
    rw [look_tab d hq]
    exact (em (Winner n q)).elim (fun l => by rw [show f q = q from ite_eq_left l]; exact l)
      (fun l => by rw [show f q = z from ite_eq_right l]; exact w)
  have seat (q) : LocalPred M (Seat Q q) :=
    fun i => ((Num.const _).look i).eq (Num.const 0)
  refine ⟨Q,fun q a t e => large_intersection (seat q) (seat t) (large q a) (large t e),?_⟩
  intro P p u
  let g := fun i => if P i then (0 : N M) else 1
  have b₀ : Inside g := graph_exists
    (Num.cond (p (Num.norm (V.root M))) (Num.const _) (Num.const _))
  let q := Cyl (tape g) (ev n)
  have a := b q ⟨tape g,rfl⟩
  have r (i) (l : i < ev n) : look q i = 0 ↔ P i := by
    rw [show q = tab (ev n) _ from rfl,look_tab (bitIn _) l,b₀.bit_tape]
    by_cases v : P i <;> simp [g,v,nz]
  have v : Winner n q := by
    have e : (fun i => i < ev n ∧ look q i = 0) = (fun i => i < ev n ∧ P i) :=
      funext fun i => propext (and_congr_right (r i))
    unfold Winner tally
    rw [e]; exact u
  refine ⟨q,by rw [show lo Q = L from lo_tab _ _]; exact a,fun i l s => (r i l).mp ?_⟩
  unfold Seat Q at s
  rwa [look_tab d a,show f q = q from ite_eq_left v] at s

end IU223FO.Fixed
