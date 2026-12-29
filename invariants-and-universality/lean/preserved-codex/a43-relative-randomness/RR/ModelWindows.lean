import RR.ModelLanePrice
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

variable {X : Γ → Real M} {I : Γ → N M} {U : Real M → Prop} {b : N M}

theorem bad_rows (ad : AD M) (n : N M) (p : ChoiceDef M P)
    (h : ∀ i, i < n → Thin (P i) (plus b n)) :
    Thin (fun x => ∃ i, i < n ∧ P i x) b := by
  apply thin_sum (F:=fun i x => i < n ∧ P i x) ad
    (fun i x => (i.lt (Num.const _)).and (p i x))
  intro i
  by_cases t : i < n
  · exact (cheaper (h i t) (monoR _ (Sle.mpr t))).sub (fun _ r => r.2)
  exact empty_price (fun _ g => t g.1) _

theorem lanes_price (ad : AD M) (n : N M) (d : Region M U) (t : Thin U (plus b n)) :
    Thin (fun y => ∃ i, i < n ∧ U (lane (S i) y)) b :=
  bad_rows ad n (P:=fun i y => U (lane (S i) y))
    (fun i y => d (laneD i.s y)) (fun i _ => lane_price (S i) t)

def trim (k : N M) (x : Real M) := tape (fun i => if i < k then bit x i else 0)

theorem trimD (k : Num A I) (a : RV A X) :
    RV A (fun z => trim (I z) (X z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (Num.cond (i.lt k.up) (bitD a.up i) (Num.const _))

theorem trim_bit (k : N M) (x : Real M) (i : N M) :
    bit (trim k x) i = if i < k then bit x i else 0 := by
  let j := Num.norm (V.root M)
  have h : Inside (fun i => if i < k then bit x i else 0) :=
    graph_exists (Num.cond (j.lt (Num.const _)) (bitD (RV.const _) j) (Num.const _))
  rw [trim,h.bit_tape]
  split
  · rw [bit_bool]
  exact b0

theorem trim_agree (k : N M) (x : Real M) : Agree (trim k x) x k :=
  fun i t => (trim_bit k x i).trans (ite_eq_left t)

theorem trim_eq (t : Agree x y k) : trim k x = trim k y := by
  apply Real.by_bit
  intro i
  rw [trim_bit,trim_bit]
  split
  next h => exact t i h
  rfl

theorem trim_inc (k : N M) (h : ∀ j, bit x j = 1 → bit y j = 1) :
    ∀ j, bit (trim k x) j = 1 → bit (trim k y) j = 1 := by
  intro j
  rw [trim_bit,trim_bit]
  split
  · exact h _
  exact id

theorem trim_cyl (k : N M) (x : Real M) : trim k (sample (Cyl x k)) = trim k x :=
  (trim_eq (agreeCyl (sample_mem _))).symm

def finiteLaw (k t L : N M) (proj : Fn M) (i j : N M) :=
  trim k (sample (proj (look t (cp i (look L j)))))

theorem finiteLawD (k t L : N M) (u : Inside f) :
    LawsD (finiteLaw k t L f) :=
  fun i j => trimD (Num.const _) (sampleD ((FnV.fixed u).call
    ((Num.const _).look (i.cp ((Num.const _).look j)))))

theorem law_at {w : N M} (c : Coins w) (t k i : N M) (p : Fn M) (x : Real M) :
    finiteLaw k t c.list p i (Grid.digit c x) = trim k (sample (p (program c.width t i x))) := by
  rw [finiteLaw,(Grid.digit_get _ _).2,program]

theorem coins_at (l : N M) : ∃ c : Coins (pow l), c.width = l := by
  obtain ⟨u,r⟩ := level_count l
  let a := tab (pow l) (val M u)
  have e (i) (c : i < pow l) : look a i = val M u i := look_tab (fnVal M u) c
  have v : Lists (Level l) (pow l) (look a) := by
    refine ⟨fun i j s t h => r.1 i j s t ((e i s).symm.trans (h.trans (e j t))),?_⟩
    intro w
    rw [r.2]
    exact ⟨fun ⟨i,y,g⟩ => ⟨i,y,(e i y).trans g⟩,fun ⟨i,y,g⟩ => ⟨i,y,(e i y).symm.trans g⟩⟩
  exact ⟨⟨l,a,v⟩,rfl⟩

end Shift
end Lottery
end Listing
end RR.Internal
