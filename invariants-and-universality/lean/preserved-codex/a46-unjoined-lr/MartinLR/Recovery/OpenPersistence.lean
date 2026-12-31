import MartinLR.Recovery.JointSection
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β τ μ g : Real M → Real M} {f h : Real M} {l e : N M}
variable {Φ : Real M → M.obj} {Y₀ : Real M → Prop} {o : AddressOrder M}

variable {p b d : N M}

open FirstJump.Coding.Internal (GridDef)
open Listing.Lottery.Shift
open FirstJump.Majorants.Internal (Event Live tests baseWord)
variable {R t : Real M} {m q : N M}

theorem look_limit (m : N M) : ∃ k, ∀ i, i < lo m → look m i < k := by
  let P := fun i k => look m i < k
  have q : Coding.Internal.Binary P := fun i k => ((Num.const m).look i).lt k
  obtain ⟨l,v⟩ := Coding.Internal.finite_later q (lo m)
    (fun i _ => ⟨S (look m i),fun _ e => Sle.mp e⟩)
  exact ⟨l,v l (refl _)⟩

def jointLimit (E : Real M) (β C : Real M → Real M)
    (i n : N M) (x r h z : Real M) (u : Real M) :=
  let v := Coding.Internal.v (strong (data C i)) x (join r (evenPart u))
  Event E (β v) (C v) (chartRow i n) (insert h z) (oddPart u)

theorem event_late (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (p : jointLimit E β C i n x r h z t) (d : N M) :
    Later fun j => jointAt E β C i (plus d (ev j)) n x r h z t := by
  obtain ⟨w,⟨h₀,h₁,h₂⟩,q⟩ := p
  let s := strong (data C i)
  let R := join r (evenPart t)
  let y := Coding.Internal.v s x R
  obtain ⟨k,b⟩ := look_limit (tests w)
  let l := plus (lo (baseWord w)) k
  obtain ⟨m,u⟩ := a.source.continuous y l
  refine ⟨m,fun j e => ?_⟩
  have z₀ := Coding.Internal.agree_limit s x R (ll e (ll (leP j j) (leQ d (ev j))))
  have c := u _ (fun i v => (z₀ i v).symm)
  exact ⟨w,⟨h₀,h₁.transfer (c.1.mono (leP ..)),
    fun i e => c.2 _ (tll (b i e) (leQ ..)) (h₂ i e)⟩,q⟩

theorem joint_limit_price (ad : AD M) (a : ProjectionData Φ o Y₀ E i g β C τ μ)
    (v : SmallMeans (data C i) d n (jointPower (S b)) h z) (x r : Real M) :
    Thin (jointLimit E β C i n x r h z) b := by
  let F := fun j => jointAt E β C i (plus d (ev j)) n x r h z
  have t : ChoiceDef M F := fun j u => jointAtD a ((Num.const d).add (j.add j)) n x r h z u
  exact (liminf_price (j:=b) ad t (fun j => ⟨j,refl _,jointAt_price ad a v x r j⟩)).sub
    (fun _ e => event_late a e d)

end MartinLR.Recovery.Hidden
