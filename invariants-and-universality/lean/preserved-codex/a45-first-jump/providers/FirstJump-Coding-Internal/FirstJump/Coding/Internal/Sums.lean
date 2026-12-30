import FirstJump.Coding.Internal.State
import RR.ModelPolarization
import RR.ModelSigma
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}

def Later (P : N M → Prop) := ∃ k, ∀ i, k ≤ i → P i

theorem laterD {P : Γ → N M → Prop} (h : Family A P) :
    D A (fun z => Later (P z)) := by
  unfold Later
  apply D.exN; apply D.allN
  let n := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le n).imp (h.up.up.test n)

theorem Later.always (h : ∀ i, P i) : Later P := ⟨0,fun i _ => h i⟩

theorem Later.map (h : Later P) (r : ∀ i, P i → Q i) : Later Q := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun i l => r i (h i l)⟩

theorem Later.both (h : Later P) (r : Later Q) : Later (fun i => P i ∧ Q i) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,r⟩ := r
  exact ⟨plus a b,fun i l => ⟨h i (ll (leP _ _) l),r i (ll (leQ _ _) l)⟩⟩

def Binary (P : N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J}, Num A I → Num A J → D A (fun z => P (I z) (J z))

theorem finite_later {P : N M → N M → Prop} (e : Binary P) (n : N M)
    (h : ∀ i, i < n → Later (P i)) : Later (fun q => ∀ i, i < n → P i q) := by
  apply D.ind (r:=fun k => k ≤ n → Later (fun q => ∀ i, i < k → P i q)) _ _ _ n (refl _)
  · let k := Num.norm (V.root M)
    apply D.imp (k.le (Num.const n))
    apply laterD
    unfold Family
    apply D.allN
    let q := Num.norm (V.last (base M))
    let i := Num.norm (V.last (base M).up)
    exact (i.lt k.up.up).imp (e i q.up)
  · exact fun _ => Later.always fun _ i e => (lt0 i e).elim
  intro k ih l
  apply ((ih (ll (.inr (next k)) l)).both (h k (Sle.mp l))).map
  intro q g i hi
  rcases ltS.mp hi with rfl|a
  · exact g.2
  exact g.1 i a

theorem scale_order (a : N M) (h : b ≤ c) : stretch a b ≤ stretch a c := by
  obtain ⟨t,rfl⟩ := apart h
  rw [stretch_assoc]
  exact Reading.stretch_ge _ _

theorem sumD (n : Num A I) (g : FnV A F) : Num A (fun z => accum (F z) (I z)) :=
  Listing.Lottery.sigmaD n g

theorem sum_eq (r : Inside f) (t : Inside g) (h : ∀ i, i < n → f i = g i) :
    accum f n = accum g n := Listing.Lottery.sigma_eq r t h

theorem sum_le (r : Inside f) (t : Inside g) (h : ∀ i, i < n → f i ≤ g i) :
    accum f n ≤ accum g n := Listing.Lottery.sigma_mono r t h

theorem sum_add (r : Inside f) (t : Inside g) (n : N M) :
    accum (fun i => plus (f i) (g i)) n = plus (accum f n) (accum g n) :=
  Listing.Lottery.sigma_add r t n

theorem add_in (r : Inside f) (t : Inside g) : Inside (fun i => plus (f i) (g i)) :=
  Listing.Lottery.inside_add r t

theorem mult_in (r : Inside f) (t : Inside g) : Inside (fun i => times (f i) (g i)) :=
  let i := Num.norm (V.root M)
  graph_exists (timesD ((FnV.fixed r).call i) ((FnV.fixed t).call i))

theorem scale_in (r : Inside f) (k : N M) : Inside (fun i => stretch (f i) k) :=
  graph_exists (stretchD ((FnV.fixed r).call (Num.norm (V.root M))) (Num.const k))

theorem absD (a : Num A I) (b : Num A J) : Num A (fun z => distance (I z) (J z)) :=
  (a.cut b).add (b.cut a)

theorem sum_scale (r : Inside f) (n k : N M) :
    accum (fun i => stretch (f i) k) n = stretch (accum f n) k := by
  apply D.ind (r:=fun d => accum (fun i => stretch (f i) k) d = stretch (accum f d) k) _ _ _ n
  · let d := Num.norm (V.root M)
    exact (accumD (scale_in r k) d).eq (stretchD (accumD r d) (Num.const _))
  · rw [accum_zero (scale_in r k),accum_zero r,zero_stretch]
  intro i ih
  rw [accum_s (scale_in r k),accum_s r,stretch_add,ih]

theorem sum_const (a k : N M) : accum (fun _ => a) (pow k) = stretch a k := by
  change times a (pow k) = _
  rw [times_comm,times_pow]

theorem abs_le (a b : N M) : distance a b ≤ plus a b :=
  Energy.dist_bound (ll (leP _ _) (leQ _ _)) (ll (leQ _ _) (leQ _ _))

theorem abs_box (x : a ≤ b) (y : c ≤ b) : distance a c ≤ b :=
  Energy.dist_bound (ll x (leQ _ _)) (ll y (leQ _ _))

theorem sum_box (v : Inside f) (h : ∀ i, i < pow n → f i ≤ b) :
    accum f (pow n) ≤ stretch b n := by
  rw [← sum_const]
  exact sum_le v (const_in _) h

theorem sum_stable (v : Inside f) (w : Inside g) (n : N M)
    (h : ∀ i, i < n → f i = g i) (b : N M) :
    distance (accum f n) b = distance (accum g n) b := by rw [sum_eq v w h]

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

theorem quadratic (a b c e : N M) :
    plus (square (distance (plus a c) (plus b e))) (ev (plus (times a e) (times b c))) =
    plus (plus (square (distance a b)) (square (distance c e)))
      (ev (plus (times a c) (times b e))) := by
  apply cancel (a:=ev (plus (times a b) (times c e)))
  have u : plus (ev (plus (times a b) (times c e))) (ev (plus (times a e) (times b c))) =
      ev (times (plus a c) (plus b e)) := by
    rw [add_times,times_add,times_add,times_comm c b]
    unfold ev
    ac_rfl
  rw [comm (square (distance (plus a c) _)),← add_assoc,u,comm (ev _),Energy.diff_sq,
    Energy.sum_sq,Energy.sum_sq]
  have v := Energy.diff_sq a b
  have w := Energy.diff_sq c e
  unfold ev at *
  calc
    _ = plus (plus (plus (square a) (square b)) (plus (square c) (square e)))
      (plus (plus (times a c) (times b e)) (plus (times a c) (times b e))) := by ac_rfl
    _ = _ := by rw [← v,← w]; ac_rfl

end FirstJump.Coding.Internal
