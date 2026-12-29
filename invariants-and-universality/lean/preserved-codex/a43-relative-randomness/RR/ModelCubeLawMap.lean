import RR.ModelCubePayoff
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

def bid (n y w : N M) :=
  if scale y ≤ n then stretch (payoff y w) (IU823FO.cut n (scale y)) else 0

theorem bidD (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun z => bid (i z) (j z) (k z)) :=
  Num.cond ((scaleD b).le a) (stretchD (payoffD b c) (a.cut (scaleD b))) (Num.const _)

theorem bid_cap (n y w : N M) : bid n y w ≤ pow n := by
  unfold bid
  split
  · rename_i h
    obtain ⟨a,v⟩ := apart h
    rw [v,Exit.cut_plus,pow,stretch_assoc]
    exact stretch_mono _ (payoff_cap _ _)
  exact zle _

theorem bid_exact (h : scale y ≤ n) (w : N M) :
    stretch (bid n y w) (scale y) = stretch (payoff y w) n := by
  obtain ⟨a,v⟩ := apart h
  rw [bid,ite_eq_left h,v,Exit.cut_plus,stretch_swap,← stretch_assoc]

def payload (o : Op M) (n x e : N M) := lo (reply o n x e)
def signal (o : Op M) (n x s : N M) := bid n (payload o n x (lo s)) (hi s)

def lawMap (b : Real M) (o : Op M) (r : N M) :=
  let n := lo r
  let x := lo (hi r)
  let t := div2 (hi (hi r))
  if hi t = 0 then stretch (bit b (lo t)) n
  else if lo (hi (lo t)) = 0 then pow n
  else signal o n x (lo (lo t))

def slot (e w : N M) := S (ev (cp (cp e w) (only 0)))

theorem signalD (o : Op M) (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun z => signal o (i z) (j z) (k z)) :=
  bidD a (replyD o a b c.lo).lo c.hi

theorem lawMap_in (b : Real M) (o : Op M) : Inside (lawMap b o) := by
  have a := Num.norm (V.root M)
  have t := (FnV.fixed (compDiv (Null M)).1).call a.hi.hi
  exact graph_exists (Num.cond (t.hi.eq (Num.const _)) (stretchD (bitD (RV.const b) t.lo) a.lo)
    (Num.cond (t.lo.hi.lo.eq (Num.const _)) (stretchD (Num.const _) a.lo)
      (signalD o a.lo a.hi.lo t.lo.lo)))

theorem lawMap_total (b : Real M) (o : Op M) : totalBox (lawMap b o) := by
  intro n x _ i _
  simp only [stageMap,lawMap,lo_cp,hi_cp]
  split
  · apply stretch_mono
    unfold bit;split
    · exact refl _
    exact zle _
  split
  · exact refl _
  exact bid_cap _ _ _

theorem signal_entry (b : Real M) (o : Op M) (n x e w : N M) :
    stageMap (lawMap b o) n (cp x (slot e w)) = bid n (payload o n x e) w := by
  simp only [stageMap,lawMap,slot,lo_cp,hi_cp,div_odd,ite_eq_right nz,only,lo_tab,signal]

theorem signal_value (b : Real M) (o : Op M) (n z e w : N M) :
    value (lawMap b o) n z (slot e w) =
      accum (fun t => bid n (payload o n (look z t) e) w) (places n) := by
  simp only [value,signal_entry]

theorem signal_in (o : Op M) (n z e w : N M) :
    Inside (fun t => bid n (payload o n (look z t) e) w) :=
  graph_exists (bidD (Num.const _)
    (replyD o (Num.const _) ((Num.const _).look (Num.norm (V.root _))) (Num.const _)).lo
    (Num.const _))

theorem program_point (b : Real M) (o : Op M) :
    ∃ g, FixedPoint (lawMap b o) g ∧ Coordinates (record g) :=
  cube_fixed_point (lawMap_in b o) (lawMap_total b o)

end RR.Internal.Cubical
