import MartinLR.Recovery.ProjectionCone
open IU16410 IU823FO IU821FO IU8111 IU8114
open Classical RR.Internal RR.Internal.Rounding FirstJump.Coding.Internal
noncomputable section
namespace MartinLR.Recovery.Signed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

theorem offset_in (u : Inside f) (k : N M) : Inside (fun i => f (plus k i)) :=
  graph_exists ((FnV.fixed u).call ((Num.const k).add (Num.norm (V.root M))))

theorem offset_sum (u : Inside f) (k m : N M) :
    accum f (plus k m) = plus (accum f k) (accum (fun i => f (plus k i)) m) := by
  have v := offset_in u k
  apply D.ind (r:=fun m =>
    accum f (plus k m) = plus (accum f k) (accum (fun i => f (plus k i)) m)) _ _ _ m
  · let m := Num.norm (V.root M)
    exact (accumD u ((Num.const k).add m)).eq ((Num.const _).add (accumD v m))
  · rw [p0,accum_zero v,p0]
  intro j l
  rw [ps,accum_s u,accum_s v,l,add_assoc]

theorem geom_finite (u : Inside f) (h : ∀ i, i < m → stretch (f i) (plus b i) ≤ B) :
    stretch (accum f m) b ≤ ev B := by
  rcases split_lt 0 m with l|l
  · have w := scale_in u b
    have e : fromIndex (fun i => stretch (f i) b) 0 = fun i => stretch (f i) b := by
      funext i
      exact ite_eq_right (lt0 i)
    have g := geometric w 0 l (B:=B) (fun i t => by rw [←stretch_assoc];exact h i t)
    rwa [e,stretch_zero,sum_scale u] at g
  rw [anti l (zle _),accum_zero u,zero_stretch]
  exact zle _

/-- Sum the early indices and their shifted tail separately. The common
two-bit slack absorbs both geometric series. -/
theorem sum_pairs (u : Inside f) (k : N M)
    (p : ∀ i, i < k → stretch (f i) (plus (S (S b)) i) ≤ B)
    (t : ∀ i, i < m → stretch (f (plus k i)) (plus (S (S b)) i) ≤ B) :
    stretch (accum f m) b ≤ B := by
  have j : accum f m ≤ accum f (plus k m) := by
    rw [comm k m,offset_sum u]
    exact leP ..
  apply ll (stretch_mono _ j)
  rw [offset_sum u]
  have g := sum_mono (geom_finite u p) (geom_finite (offset_in u k) t)
  rw [←stretch_add,stretch_s,stretch_s] at g
  apply cancel_stretch (n:=S (S 0))
  rw [stretch_s,stretch_s,stretch_zero,stretch_s,stretch_s,stretch_zero]
  exact g
end MartinLR.Recovery.Signed
