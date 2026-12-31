import Edge.Sampler
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {α : Fn M} {s₀ : N M}

def clean (e : N M) (P : Real M) (α : Fn M) (k : N M) (Y : Real M) :=
  ∀ n, k ≤ n → ∀ t, ¬overweight e P α n t Y

/-- Every sampled random output belongs to one of the effective closed
restrictions on which this particular supplier has no atom. -/
theorem sample_clean (e : N M) (a : diffuse s₀ α) (u : Computes (bit P) α)
    (s : Directed.Sample P s₀ Y) : ∃ k, clean e P α k Y := by
  obtain ⟨V,b,c⟩ := s
  obtain ⟨k,z⟩ := CohenInternal.summable (flagged_stages e s₀ u) (flagged_price e u a) b
  refine ⟨k,fun n l t g => ?_⟩
  obtain ⟨j,r⟩ := Runs.prefix c (α n)
  let w := Cyl Y (α n)
  let m := plus (S w) (plus t j)
  have h := sample_agrees Y (α n)
  exact z n l m ⟨w,tll (next _) (leP _ _),(r.change h).grow (ll (leQ _ _) (leQ _ _)),
    over_grow (ll (leP _ _) (leQ _ _)) (over_move h g)⟩

theorem clean_atom (h : clean e P α k Y) (l : N M) : Thin (atom e P Y) l := by
  let n := plus k l
  have d := hit_stages e P Y
  have r : Stages (join P Y) (fun _ => trial e P Y (α n)) :=
    ⟨fun _ => d.localAt _,fun _ => d.grow _,d.check (kon _) ident.right.left ident.right.right⟩
  obtain ⟨U,_,_,eq⟩ := r.realize
  refine ⟨U,(bound_iff U l).mpr ?_,?_⟩
  · intro t
    change stretch (size (stage U l t) t) l ≤ pow t
    rw [show stage U l t = trial e P Y (α n) t from funext fun V => propext (eq _ _ _)]
    exact ll (CohenInternal.exponent_le _ (leQ k l))
      ((total _ _).resolve_right (h n (leP _ _) t))
  intro V g
  obtain ⟨t,b⟩ := Runs.prefix g (α n)
  exact stage_open _ ((eq l t V).mpr b)

theorem cleanR (e : N M) (k : N M) (u : Computes (bit P) α) :
    Region M (clean e P α k) := by
  intro Γ A x v
  apply D.allN
  let n := Num.norm (IU823FO.V.last A)
  apply D.imp ((Num.const k).le n)
  apply D.allN
  let t := Num.norm (IU823FO.V.last A.up)
  exact ((stretchD (Num.const 1) t).lt (stretchD (trialSizeD (Num.const _) (RV.const _)
    v.up.up ((FnV.fixed u.1).call n.up) t) n.up)).neg

end Edge
