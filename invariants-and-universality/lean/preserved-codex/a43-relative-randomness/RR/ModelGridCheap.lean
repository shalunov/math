import RR.ModelGridBound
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
variable {τ : N M}
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {α β γ δ ε ζ η : Fn M}

theorem decoded_reply (v : FixedPoint (lawMap baseTape o) g) (u : Decoded o g e r)
    (h : BoundAt (record g) (coordinate (slot e w)) 0 (S 1) (S t)) :
    ∃ y, y ≤ r ∧ Fires o (record g) e y ∧
      stretch (payoff (lo y) w) t < pow (scale (lo y)) := by
  have m : Inside (fun i : N M => scale (lo i)) :=
    graph_exists (scaleD (Num.norm (V.root _)).lo)
  obtain ⟨d,c⟩ := finite_bound m (S r)
  obtain ⟨p,b⟩ := strict_upper v.1 h
  let l := S (plus (slot e w) p)
  obtain ⟨n,z,k,a,s,j⟩ := v.2.2 (plus l r) d
  have q := j (slot e w) p (tll (ltS.mpr (leP _ _)) (leP _ _))
    (tll (ltS.mpr (leQ _ _)) (leP _ _))
  obtain ⟨i,y,b₀⟩ := low_bid (low_value q b)
  obtain ⟨x,p₀⟩ := reply_correct v.1 (f:=lawMap baseTape o) (n:=n) (z:=z)
    ⟨a,s,j⟩ y u (leQ _ _)
  exact ⟨_,x,p₀,low_payoff (ll (c _ (ltS.mpr x)) k) b₀⟩

theorem uniform_cheap (v : FixedPoint (lawMap baseTape o) g) (b : Brackets f) (n : N M) :
    ∃ r, ∀ τ m k, τ ≤ m → m < n → k < pow (mesh m) → Hits o (record g) (cp τ (cp m k)) →
      ∀ j, Affordable (record f) (record g) (cp τ (cp m k)) (S (precision m)) j →
        ∃ y, y ≤ r ∧ Fires o (record g) (cp τ (cp m k)) y ∧
          stretch (cost f j (lo y)) (precision m) < pow (scale (lo y)) := by
  obtain ⟨r,a⟩ := bounded_decoders v.1.inside o (programLength n)
  refine ⟨r,fun τ m k m₀ l t h j q => ?_⟩
  obtain ⟨s,u,d⟩ := a _ (mesh_in_list m₀ l t) h
  obtain ⟨w,z,y⟩ := q
  obtain ⟨x,p,o,c⟩ := decoded_reply v d y
  exact ⟨x,ll p u,o,llt (stretch_mono _ (cost_bound b z _))
    (llt (by rw [stretch_s];exact leP _ _) c)⟩

end RR.Internal.Cubical
