import RR.ModelWalkLoss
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
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

variable {b : N M} {I : Γ → N M}

def tokens (b n : N M) (f : Fn M) (z : N M) :=
  ∃ w i, Box n b w ∧ i < f w ∧ z = cp w i
def totalWords (b n : N M) (f : Fn M) := count (tokens b n f)

theorem tokensD (b : N M) {L : Γ → N M} {X : Γ → Fn M}
    (n : Num A I) (u : FnV A X) (z : Num A L) :
    D A (fun t => tokens b (I t) (X t) (L t)) := by
  apply D.exN
  apply D.exN
  let w := (Num.norm (V.last A)).up
  let i := Num.norm (V.last A.up)
  exact (boxD n.up.up (Num.const _) w).and
    ((i.lt (u.up.up.call w)).and (z.up.up.eq (w.cp i)))

theorem wordsD (b : N M) {X : Γ → Fn M} (n : Num A I) (u : FnV A X) :
    Num A (fun t => totalWords b (I t) (X t)) :=
  countD (P:=fun t => tokens b (I t) (X t)) (tokensD b n.up u.up (Num.norm (V.last _)))

theorem word_list (u : Inside f) (v : Inside a) (h : Lists (Box n b) m a) :
    Card (tokens b n f) (sigma m (fun i => f (a i))) := by
  let z := Num.norm (V.root M)
  have t := pile_card (R:=fun i j => j < f (a i)) (n:=m) (f:=fun i => f (a i))
    (fun i j => j.lt ((FnV.fixed u).call ((FnV.fixed v).call i)))
    (graph_exists ((FnV.fixed u).call ((FnV.fixed v).call z)))
    (fun _ _ => segment_card _)
  apply t.map (f:=fun x => cp (a (lo x)) (hi x))
    (graph_exists (((FnV.fixed v).call z.lo).cp z.hi))
  · rintro _ _ ⟨i,j,g,_,rfl⟩ ⟨k,l,p,_,rfl⟩ y
    simp only [lo_cp,hi_cp] at y
    obtain ⟨s,rfl⟩ := cp_inj y
    rw [h.1 _ _ g p s]
  intro x
  constructor
  · rintro ⟨w,i,b,e,rfl⟩
    obtain ⟨k,g,rfl⟩ := (h.2 _).mp b
    exact ⟨_,⟨k,i,g,e,rfl⟩,by rw [lo_cp,hi_cp]⟩
  rintro ⟨_,⟨i,j,g,p,rfl⟩,rfl⟩
  rw [lo_cp,hi_cp]
  exact ⟨_,_,h.has g,p,rfl⟩

theorem tokens_card (b n : N M) (u : Inside f) :
    Card (tokens b n f) (totalWords b n f) := by
  obtain ⟨a,v⟩ := box_card b n
  have h := word_list u (fnVal M a) v
  rw [totalWords,h.value]
  exact h

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
