import F223Orientation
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
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
variable {X Y' E' : N M → Prop} {i' j' : N M}

def relates (n : N M) (X Y : N M → Prop) (j : N M) :=
  X (lo j) ∧ Y (lo (hi j)) ∧ Carries n (hi (hi j)) (lo j) (lo (hi j))

def tag (n j : N M) :=
  if Takes n (lo j) (hi (hi j)) then cp 0 (lo j) else cp 1 (lo (hi j))

def frequency (n : N M) (X : N M → Prop) :=
  ∀ i, X i → Level n i ∧ ∃ k, On n i k

theorem tag_inside (n : N M) : Inside (tag n) := by
  let k := Num.norm (V.root M)
  exact graph_exists (Num.cond (takesD n k.lo k.hi.hi)
    ((Num.const _).cp k.lo) ((Num.const _).cp k.hi.lo))

theorem pack_eq (h : lo i' = lo j') (e : lo (hi i') = lo (hi j'))
    (g : hi (hi i') = hi (hi j')) : i' = j' := by
  have v : hi i' = hi j' :=
    (unpair _).symm.trans ((congr (congrArg cp e) g).trans (unpair _))
  exact (unpair _).symm.trans ((congr (congrArg cp h) v).trans (unpair _))

theorem unique_tip (g : Takes n w l) (k : Takes n b s) (t : w = b) : l = s := by
  subst b
  exact g.2.symm.trans k.2

theorem tag_injective (p : frequency n X) (q : frequency n Y')
    (u : relates n X Y' i') (v : relates n X Y' j') (z : tag n i' = tag n j') :
    i' = j' := by
  unfold tag at z
  by_cases i : Takes n (lo i') (hi (hi i')) <;>
    by_cases j : Takes n (lo j') (hi (hi j')) <;>
      simp only [i,j,ite_true,ite_false] at z
  · have e := (cp_inj z).2
    have g := unique_tip i j e
    have f := u.2.2
    rw [g,e] at f
    exact pack_eq e (carries_unique (q _ u.2.1).1 (q _ v.2.1).1 f v.2.2) g
  · exact (nz (cp_inj z).1.symm).elim
  · exact (nz (cp_inj z).1).elim
  have a := (orient (p _ u.1).2 u.2.2).resolve_left i
  have b := (orient (p _ v.1).2 v.2.2).resolve_left j
  have e := (cp_inj z).2
  have g := unique_tip a b e
  have f := u.2.2
  rw [g,e] at f
  exact pack_eq (carries_injective (p _ u.1).1 (p _ v.1).1 f v.2.2) e g

def endpoint (X : N M → Prop) (a j : N M) := lo j = a ∧ X (hi j)

theorem endpoint_card (e : IU821FO.Card X m) (a : N M) :
    IU821FO.Card (endpoint X a) m := by
  apply e.map (f:=cp a) (graph_exists ((Num.const _).cp (Num.norm (V.root M))))
    (fun _ _ _ _ g => (cp_inj g).2)
  intro j
  constructor
  · exact fun k => ⟨hi j,k.2,by rw [← k.1,unpair]⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨lo_cp _ _,by rwa [hi_cp]⟩

/-- All nonconstant frequency incidences among two internal finite
families. The set of edges can be any internally finite subgraph.
The bound is uniform in both the level and the number of colors. -/
theorem incidence_bound (p : frequency n X) (q : frequency n Y')
    (x : IU821FO.Card X m) (y : IU821FO.Card Y' l) (e : IU821FO.Card E' s)
    (hs : ∀ i, E' i → relates n X Y' i) :
    s ≤ plus m l := by
  have z : IU821FO.Card (fun t => endpoint X 0 t ∨ endpoint Y' 1 t) (plus m l) :=
    (endpoint_card x 0).add (endpoint_card y 1)
      (fun _ a b => nz (b.1.symm.trans a.1)) (fun _ => Iff.rfl)
  apply e.le z (tag_inside n) _ (fun i j a b => tag_injective p q (hs i a) (hs j b))
  intro i h
  unfold tag
  split
  · left
    exact ⟨lo_cp _ _,by rw [hi_cp]; exact (hs i h).1⟩
  right
  exact ⟨lo_cp _ _,by rw [hi_cp]; exact (hs i h).2.1⟩

end IU223FO.Fixed
