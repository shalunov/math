import RR.ModelBanks
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

def RowsD (L : N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → RV A (fun t => L (i t))

variable {L K : N M → Real M} {t : N M}
def votes (L : N M → Real M) (n k : N M) := tally (fun i => bit (L i) k = 1) n

theorem tallyD {P : Γ → N M → Prop} {n : Γ → N M}
    (h : D A.up (fun z => P z.1 (asN M z.2))) (l : Num A n) :
    Num A (fun z => tally (P z) (n z)) :=
  Num.iter (s:=fun t i y => if P t i then S y else y) (Num.const _) l
    (Num.cond h.up (Num.norm (V.last A.up)).s (Num.norm (V.last A.up)))

theorem votesD {B : Γ → N M → Real M} {v l : Γ → N M}
    (h : RV A.up (fun z => B z.1 (asN M z.2))) (a : Num A v) (b : Num A l) :
    Num A (fun z => votes (B z) (v z) (l z)) :=
  tallyD (P:=fun z i => bit (B z i) (l z) = 1) ((bitD h b.up).eq (Num.const _)) a

def threshold (n t j : N M) (L : N M → Real M) :=
  tape (fun k => if plus t j < votes L n k then 1 else 0)

theorem thresholdD {B : Γ → N M → Real M} {v l q : Γ → N M}
    (a : Num A v) (b : Num A l) (c : Num A q) (h : RV A.up (fun z => B z.1 (asN M z.2))) :
    RV A (fun z => threshold (v z) (l z) (q z) (B z)) := by
  apply FnV.tape
  have r : RV A.up.up (fun z => B z.1.1 (asN M z.2)) := by
    apply V.pull (B:=A.up.up) (r:=fun x => (x.1.1,x.2)) h
    intro t ht
    rcases ht with rfl|⟨x,hx,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩
  exact Num.cond ((b.up.add c.up).lt
    (votesD (B:=fun z => B z.1) r a.up (Num.norm (V.last A)))) (Num.const _) (Num.const _)

theorem threshold_spec (d : RowsD L) (n t j k : N M) :
    bit (threshold n t j L) k = 1 ↔ plus t j < votes L n k := by
  let i := Num.norm (V.root M)
  have a := votesD (B:=fun _ => L) (d (Num.norm (V.last (base M)))) (Num.const n) i
  have u : Inside (fun k => if plus t j < votes L n k then (1 : N M) else 0) :=
    graph_exists (Num.cond ((Num.const _).lt a) (Num.const _) (Num.const _))
  by_cases l : plus t j < votes L n k <;>
    simp only [threshold,u.bit_tape,l,ite_true,ite_false,b1,b0,Ne.symm nz]

def five (m : N M) := plus (ev (ev m)) m
def eight (m : N M) := ev (ev (ev m))

theorem threshold_gap (h : j < m) : Path.Reliable (eight m) m (S (plus (five m) j)) := by
  constructor
  · exact ltS.mpr (ll (leP _ (ev m)) (ll (leP _ m) (leP _ _)))
  have e : S (plus (five m) j) ≤ plus (five m) m := Sle.mpr (strictR _ h)
  apply ll (monoR (ev m) e)
  change plus (ev m) (plus (plus (ev (ev m)) m) m) ≤ plus (ev (ev m)) (ev (ev m))
  rw [add_assoc (ev (ev m)) m m,comm (ev (ev m)),← add_assoc]
  exact refl _

theorem threshold_exact {B : N M → Prop} (l : RowsD L) (b : LocalPred M B)
    (s : tally B (eight m) ≤ m) (u : j < m)
    (h : ∀ i, i < eight m → ¬B i → L i = x) :
    threshold (eight m) (five m) j L = x := by
  apply Real.by_mem
  intro k
  rw [←bit_one,←bit_one,threshold_spec l,←Sle]
  have t := sum_mono s s
  have g := threshold_gap u
  apply tally_reliable b b _ _ (llt t g.1) (ll (monoL _ t) g.2)
  · exact fun i => (bitD (l i) (Num.const _)).eq (Num.const _)
  intro i d e _
  rw [h _ d e]

end Lottery

end Listing
end RR.Internal
