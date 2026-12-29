import RR.ModelCubeLawMap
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

theorem sum_union {r : Fn M} (u : Inside f) (v : Inside g) (w : Inside r)
    (s : ∀ i, i < n → plus (f i) (g i) ≤ r i) :
    plus (accum f n) (accum g n) ≤ accum r n := by
  apply D.ind (r:=fun i => i ≤ n → plus (accum f i) (accum g i) ≤ accum r i) _ _ _ n (refl _)
  · have i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((accumD u i).add (accumD v i)).le (accumD w i))
  · intro _
    rw [accum_zero u,accum_zero v,accum_zero w,p0]
    exact refl _
  intro i h a
  rw [accum_s u,accum_s v,accum_s w,add_swap]
  exact sum_mono (h (ll (.inr (next _)) a)) (s _ (Sle.mp a))

theorem times_union (u : plus a b ≤ c) (k : N M) :
    plus (times k a) (times k b) ≤ times k c := by
  rw [← times_add,times_comm,times_comm k]
  exact times_mono u _

theorem score_union {r : Fn M} {C : N M → N M → Prop}
    (v : SeqDef M C) (u : Inside f) (w : Inside g) (p : Inside r)
    (e : ∀ i, plus (f i) (g i) ≤ r i) (h n : N M) :
    plus (score C h n f) (score C h n g) ≤ score C h n r := by
  rw [score,score,score,add_swap]
  apply sum_mono _ (times_union (e _) _)
  apply sum_union (weighted_rows v u _) (weighted_rows v w _) (weighted_rows v p _)
  intro i _
  have y {b : Fn M} (z : Inside b) : Inside (weighted C b i) :=
    graph_exists (weightedD v z (Num.const _) (Num.norm (V.root M)))
  exact sum_union (y u) (y w) (y p) (fun j _ => times_union (e j) _)

theorem split_flag (w i n k : N M) :
    plus (flag (extra w (compareAt i 1 1 n)) k) (flag (extra w (compareAt i 0 1 n)) k) ≤
      flag w k := by
  simp only [flag,extra_spec]
  have q := coordinates (rational_brackets k)
  by_cases h : Shows w (record (rational k))
  · rw [ite_eq_left h]
    split
    · rename_i r
      rw [ite_eq_right (fun s => q.separate i 1 n r.2 s.2),p0]
      exact refl _
    rw [zp];split
    · exact refl _
    exact zle _
  simp only [h,false_and,ite_false,p0]
  exact refl _

theorem bid_union (y w i n l : N M) :
    plus (bid l y (extra w (compareAt i 1 1 n))) (bid l y (extra w (compareAt i 0 1 n))) ≤
      bid l y w := by
  by_cases h : scale y ≤ l
  · simp only [bid,ite_eq_left h,← stretch_add]
    exact stretch_mono _ (score_union (clippedD _ _) (flag_in _) (flag_in _) (flag_in _)
      (split_flag _ _ _) _ _)
  simp only [bid,ite_eq_right h,p0]
  exact refl _

theorem value_union (b : Real M) (o : Op M) (n z e w i k : N M) :
    plus (value (lawMap b o) n z (slot e (extra w (compareAt i 1 1 k))))
      (value (lawMap b o) n z (slot e (extra w (compareAt i 0 1 k)))) ≤
    value (lawMap b o) n z (slot e w) := by
  rw [signal_value,signal_value,signal_value]
  exact sum_union (signal_in _ _ _ _ _) (signal_in _ _ _ _ _) (signal_in _ _ _ _ _)
    (fun _ _ => bid_union _ _ _ _ _)

end RR.Internal.Cubical
