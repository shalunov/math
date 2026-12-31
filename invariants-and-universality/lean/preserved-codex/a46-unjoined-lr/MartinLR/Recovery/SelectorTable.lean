import MartinLR.Recovery.Modulus
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (wordCap cap_spec)

def response (s : Real M) (k n : N M) (c : Real M) :=
  if ∃ w, Common s k n c w then cp 1 (minim (Common s k n c)) else cp 0 0

def accept (v : N M) : Option (N M) := if lo v = 1 then some (hi v) else none

def table (n l : N M) (c : Real M) := accept (look l (Cyl c n))

theorem responseD (s : Real M) (k n : N M) (c : RV A C) :
    Num A (fun z => response s k n (C z)) := by
  have p : Family A (fun z => Common s k n (C z)) :=
    commonD s k (Num.const _) c.up (Num.norm (V.last A))
  exact Num.cond (D.exN (r:=fun z => Common s k n (C z)) p) ((Num.const 1).cp (minD p)) (Num.const _)

theorem response_local (s : Real M) (k : N M) (u : Agree c t (ev n)) :
    response s k n c = response s k n t := by
  have q : Common s k n c = Common s k n t := funext (common_local _ _ · u)
  unfold response
  rw [q]

theorem response_spec (s : Real M) (k n : N M) (c : Real M) :
    (∀ w, accept (response s k n c) = some w → Common s k n c w) ∧
    (accept (response s k n c) = none → ¬∃ w, Common s k n c w) := by
  unfold response
  split
  · rename_i h
    have v := (min_spec (P:=Common s k n c) (fun w =>
      commonD s k (Num.const _) (RV.const _) w) h).1
    rw [accept,lo_cp,hi_cp,ite_eq_left rfl]
    exact ⟨fun w e => Option.some.inj e ▸ v,fun e => nomatch e⟩
  rename_i h
  rw [accept,lo_cp,ite_eq_right (Ne.symm nz)]
  exact ⟨(fun _ e => nomatch e),fun _ => h⟩

def selectorCode (s : Real M) (k n : N M) :=
  tab (wordCap (ev n)) (fun w => response s k n (sample w))

theorem read_selector (s : Real M) (k n : N M) (c : Real M) :
    table (ev n) (selectorCode s k n) c = accept (response s k n c) := by
  have v : Inside (fun w => response s k n (sample w)) :=
    graph_exists (responseD s k n (sampleD (Num.norm (V.root M))))
  rw [table,selectorCode,look_tab v (cap_spec _ _ ⟨_,rfl⟩),
    ←response_local s k (agreeCyl (sample_mem (Cyl c (ev n))))]

def Correct (s : Real M) (k : N M) (g : Real M → Option (N M)) :=
  ∀ c y, Move (evenPart c) (oddPart c) y s →
    ∀ w, g c = some w → w = Cyl y k

theorem correct_matches {g : Real M → Option (N M)} (v : Correct s k g) :
    Matches s k g := by
  intro j
  apply empty_price
  intro c e
  obtain ⟨y,p⟩ := move_total (evenPart c) (oddPart c) s
  exact e fun w u => ⟨y,p,v c y p w u⟩

theorem selector (ad : AD M) (a : Strip i s) (k j : N M) :
    ∃ m l, Correct s k (table m l) ∧ Thin (fun c => table m l c = none) j := by
  obtain ⟨n,p⟩ := stable_finite ad a k j
  refine ⟨ev n,selectorCode s k n,?_,p.sub ?_⟩
  · intro c y u w e
    rw [read_selector] at e
    exact ((response_spec s k n c).1 w e y (u n)).symm
  intro c e
  rw [read_selector] at e
  exact (response_spec s k n c).2 e

end Triangle
end MartinLR.Recovery
