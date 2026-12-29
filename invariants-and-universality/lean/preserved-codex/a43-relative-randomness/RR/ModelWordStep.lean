import RR.ModelWordCons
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

variable {b v w : N M} {I J : Γ → N M}

theorem cons_unique (u : Box n b w) (t : Box n b v)
    (e : consWord n i w = consWord n j v) : i = j ∧ w = v := by
  have h (k) := congrArg (fun a => IU823FO.look a k) e
  exact ⟨by simpa only [cons_head] using h 0,
    u.eq t (fun l g => by simpa only [cons_tail _ _ g] using h (S l))⟩

theorem cons_fn (u : Inside f) (n : N M) (i : Num A I) :
    FnV A (fun t w => f (consWord n (I t) w)) :=
  (FnV.fixed u).call (consD n i.up (Num.norm (V.last _)))

theorem words_step (u : Inside f) (b n : N M) :
    totalWords b (S n) f =
      sigma b (fun i => totalWords b n (fun w => f (consWord n i w))) := by
  let R := fun i => tokens b n (fun w => f (consWord n i w))
  have a : SeqDef M R := fun i z => tokensD b (Num.const n) (cons_fn u n i) z
  let z := Num.norm (V.root M)
  have c : Inside (fun i => totalWords b n (fun w => f (consWord n i w))) :=
    graph_exists (wordsD b (Num.const n) (cons_fn u n z))
  have t := pile_card (n:=b) a c (fun i _ => tokens_card _ _
    (f:=fun w => f (consWord n i w)) (graph_exists ((FnV.fixed u).call (consD n (Num.const i) z))))
  let g := fun j : N M => cp (consWord n (lo j) (lo (hi j))) (hi (hi j))
  have d : Inside g := graph_exists ((consD n z.lo z.hi.lo).cp z.hi.hi)
  unfold totalWords
  apply Card.value
  apply t.map d
  · rintro _ _ ⟨i,_,_,⟨w,k,p,_,rfl⟩,rfl⟩ ⟨j,_,_,⟨v,l,h,_,rfl⟩,rfl⟩ e
    simp only [g,lo_cp,hi_cp] at e
    obtain ⟨x,rfl⟩ := cp_inj e
    obtain ⟨rfl,rfl⟩ := cons_unique p h x
    rfl
  intro x
  constructor
  · rintro ⟨w,j,h,e,rfl⟩
    obtain ⟨i,v,l,p,rfl⟩ := cons_split h
    exact ⟨_,⟨i,_,l,⟨v,j,p,e,rfl⟩,rfl⟩,by simp only [g,lo_cp,hi_cp]⟩
  rintro ⟨_,⟨i,_,l,⟨w,k,p,e,rfl⟩,rfl⟩,rfl⟩
  simp only [g,lo_cp,hi_cp]
  exact ⟨_,_,cons_box l p,e,rfl⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
