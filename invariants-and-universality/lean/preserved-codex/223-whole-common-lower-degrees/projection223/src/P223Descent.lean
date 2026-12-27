import P223Cones
import S223Single
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

def seen (x : Real M) (G : M.obj) (B : Real M) (d k : M.obj) :=
  ∃ z y : Real M, GoodAt G B z y ∧ degree (join x z) = d ∧ degree (stripe y 0) = k

/-- Only the output degree must be unique. Real representatives are not chosen. -/
def descend (x : Real M) (G : M.obj) (B : Real M) :=
  array M (degreeSpace M) (fun d => pick (degree x) (seen x G B d))

theorem descent_spec (x : Real M) (G : M.obj) (B : Real M) (z : Real M) :
    read M (descend x G B) (degree z) = pick (degree x) (seen x G B (degree z)) := by
  unfold descend
  apply array_read (f:=fun d => pick (degree x) (seen x G B d)) _ (degree_bound z)
  apply array_spec
  apply V.pick (r:=seen x G B) (V.const _)
  unfold seen GoodAt
  repeat' first | with_reducible apply IU821FO.relD | with_reducible apply IU821FO.allOpenD |
    with_reducible apply stripeD | cp223step

theorem descent_map (x : Real M) (G : M.obj) (B : Real M) : isMap M (descend x G B) := by
  intro z
  rw [descent_spec]
  rcases (pick_iff (degree x) (seen x G B (degree z)) _).mp rfl with h|h
  · obtain ⟨_,y,_,_,e⟩ := h.1
    exact ⟨_,e⟩
  exact ⟨_,h.1.symm⟩

theorem descent_at (o : Obstruction x 1 G C₀ E₀) {z v : Real M} (g : GoodAt G E₀ z v) :
    value (descend x G E₀) x z = degree (stripe v 0) := by
  rw [value,descent_spec]
  apply pick_spec (p:=seen x G E₀ (degree (join x z))) ⟨z,v,g,rfl,rfl⟩
  rintro _ ⟨u,y,h,d,rfl⟩
  obtain ⟨j,hj,e⟩ := o.invariant _ _ _ _ h g d 0 o.positive
  have z0 : j = 0 := (ltS.mp hj).resolve_right (lt0 j)
  rwa [z0] at e

def DiffuseLaw (R : M.obj) (x : Real M) :=
  ∀ d, AE M (fun z => value R x z ≠ d)

theorem descent_diffuse (o : Obstruction x 1 G C₀ E₀) :
    DiffuseLaw (descend x G E₀) x := by
  intro d
  apply (o.paired.both (o.atomless d)).imp
  rintro z ⟨⟨v,_,g,_⟩,h⟩
  rw [descent_at o g]
  exact h v g 0 o.positive

theorem charged_iff (ad : AD M) (R : M.obj) (x : Real M) (d : M.obj) :
    charged R x d ↔ AE M (fun z => Lower M d (value R x z)) := by
  have c := finite_countable (single_fin M M.empty)
  refine ⟨fun p => ?_,tpPos c⟩
  apply (zero_one_of_ad M ad c (fun t => Lower M d (value R x (row M t M.empty)))
    (by unfold Lower value row; cp223) ?_).resolve_right p
  intro r t _ _ h
  unfold value
  rw [jcong (x:=x) rfl (tail_degree (h _ (single_mem.mpr rfl)))]

/-- A positive cone at the fixed base suffices for the literal pair of
records. Both finite tags can be zero. -/
theorem decode_on_positive (o : Obstruction x 1 G C₀ E₀)
    (p : charged (descend x G E₀) x (degree x)) : False := by
  apply (charge_cone _ _ _).mp p
  apply o.paired.imp
  rintro z ⟨v,u,g,h,l⟩ q
  obtain ⟨j,hj,e⟩ := l _ o.positive
  rw [descent_at o g] at q
  obtain ⟨r,hr,le⟩ := q
  have b := le.trans ((degree_eq _ _).mp hr).1
  have c : TLe x (join (record v 0 0) (record u j 0)) :=
    (b.trans (join_l _ _)).trans (join_l _ _)
  obtain ⟨code,run⟩ := (degree_order_iff _ _).mp c
  exact o.failure _ _ _ g h _ _ o.positive hj e 0 0 code run

theorem descent_avoids (o : Obstruction x 1 G C₀ E₀) :
    AE M (fun z => ¬Cone M x (value (descend x G E₀) x z)) :=
  not_not.mp (fun h => decode_on_positive o ((charge_cone _ _ _).mpr h))

end IU223FO.Project
