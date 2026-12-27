import F223Area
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
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def spanN (a b : N M) :=
  if a ≤ b then IU823FO.offset a b else IU823FO.offset b a

theorem spanND {i j : Γ → N M} (a : Num A i) (b : Num A j) :
    Num A (fun t => spanN (i t) (j t)) := by
  unfold spanN IU823FO.offset
  apply Num.cond (a.le b)
  · apply Num.pick
    exact b.up.eq (a.up.add (Num.norm (V.last _)))
  apply Num.pick
  exact a.up.eq (b.up.add (Num.norm (V.last _)))

theorem spanN_cases (a b : N M) :
    a = plus b (spanN a b) ∨ b = plus a (spanN a b) := by
  by_cases k : a ≤ b
  · right
    obtain ⟨j,rfl⟩ := IU821FO.apart k
    rw [spanN,ite_eq_left k,IU823FO.offset_eq]
  left
  obtain ⟨j,rfl⟩ := IU821FO.apart (.inr ((total _ _).resolve_left k))
  rw [spanN,ite_eq_right k,IU823FO.offset_eq]

def straight (a b c d : N M) := plus (area a c) (area b d)
def crossed (a b c d : N M) := plus (area a d) (area b c)

theorem shifted (b d r s : N M) :
    straight (plus b r) b (plus d s) d =
      plus (crossed (plus b r) b (plus d s) d) (area r s) := by
  have e (a c t v : N M) : plus (plus (plus a c) (plus t v)) a =
      plus (plus (plus a t) (plus a c)) v := by
    rw [←add_assoc (plus a c) t v,add_assoc (plus (plus a c) t) v a,IU823FO.comm v a,←add_assoc,
      add_assoc (plus a c) t a,IU823FO.comm t a,IU823FO.comm (plus a c) (plus a t)]
  unfold straight crossed
  rw [area_distrib',area_distrib,area_distrib,area_distrib']
  exact e _ _ _ _

theorem area_balance (a b c d : N M) :
    straight a b c d ≤ plus (crossed a b c d) (area (spanN a b) (spanN c d)) := by
  have h (a b c d : N M) (u : a = plus b (spanN a b)) (v : c = plus d (spanN c d)) :
      straight a b c d = plus (crossed a b c d) (area (spanN a b) (spanN c d)) := by
    have g := shifted b d (spanN a b) (spanN c d)
    rwa [←u,←v] at g
  rcases spanN_cases a b with u|u <;> rcases spanN_cases c d with v|v
  · exact .inl (h _ _ _ _ u v)
  · have k := shifted b c (spanN a b) (spanN c d)
    rw [←u,←v] at k
    exact ll (by change crossed a b d c ≤ straight a b d c; rw [k]; exact leP _ _) (leP _ _)
  · have k := shifted a d (spanN a b) (spanN c d)
    rw [←u,←v] at k
    have t : crossed b a c d ≤ straight b a c d := by rw [k]; exact leP _ _
    unfold crossed straight at t
    rw [IU823FO.comm,IU823FO.comm (area b c)] at t
    exact ll t (leP _ _)
  have k := shifted a c (spanN a b) (spanN c d)
  rw [←u,←v] at k
  unfold crossed straight at k
  rw [IU823FO.comm,IU823FO.comm (area b c)] at k
  exact .inl k

theorem area_square (a b : N M) :
    straight a b a b = plus (crossed a b a b) (area (spanN a b) (spanN a b)) := by
  rcases spanN_cases a b with u|u
  · have k := shifted b b (spanN a b) (spanN a b)
    rwa [←u] at k
  have k := shifted a a (spanN a b) (spanN a b)
  rw [←u] at k
  unfold crossed straight at k
  rw [IU823FO.comm,IU823FO.comm (area b a)] at k
  exact k

end IU223FO.Fixed
