import FirstJump.Internal.Shifted.Condition
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


variable {F : Real M → M.obj} {L : Real M → Real M → Prop}

def Eligible (L : Real M → Real M → Prop) (d : N M) (y r : Real M) :=
  ∃ b B t m, y = present b B t ∧ L b B ∧
    Minimum (K b (Names B)) m ∧ ConditionP b B m t r d

theorem minimumKD (a : RV A x) (p : RV A y) (c : RV A z) :
    D A (fun v => Minimum (K (x v) (Names (y v))) (z v)) :=
  minimumD (U:=fun t => K (x t) (Names (y t))) c (KvarD a p c)
    (KvarD a.up p.up (RV.view (V.last _)))

theorem eligibleD (d : BiRegion M L) : DefCollection M (Eligible L) := by
  intro Γ A i x r n a v
  unfold Eligible
  apply D.exR
  apply D.exR
  apply D.exR
  apply D.exR
  let b := (RV.view (V.last A)).up.up.up
  let B := (RV.view (V.last A.up)).up.up
  let t := (RV.view (V.last A.up.up)).up
  let m := RV.view (V.last A.up.up.up)
  exact (Representation.eqD a.up.up.up.up (presentVarD b B t)).and
    ((d b B).and ((minimumKD b B m).and (conditionD b B m t v.up.up.up.up n.up.up.up.up)))

theorem eligible_cofinal (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) (c : Cofinal (Source F))
    (sec : ∀ b, ∃ B, Coordinates B ∧ L b B) :
    Cofinal (fun y => ∃ i, InCollection F (Eligible L) i y) := by
  obtain ⟨z,q⟩ := condition_p ad dc f u c
  intro x
  let b := join z x
  obtain ⟨B,h,l⟩ := sec b
  obtain ⟨m,s,k⟩ := q b (join_l _ _) B h
  obtain ⟨t,g⟩ := k.exists_mem
  obtain ⟨r,v⟩ := f.2.1 (present b B t)
  obtain ⟨i,p⟩ := g r v
  exact ⟨_,(join_r _ _).trans (join_l _ _),i,r,v,b,B,t,m,rfl,l,s.1,p⟩

/-- Any internally definable family with nonempty sections works here.
This selection step does not need a preliminary Borel lift or a choice
of a representative in every output degree. -/
theorem select_family (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) (c : Cofinal (Source F)) (d : BiRegion M L)
    (sec : ∀ b, ∃ B, Coordinates B ∧ L b B) :
    ∃ i v, Selected (InCollection F (Eligible L) i) v :=
  select_degree ad dc f (eligibleD d) (eligible_cofinal ad dc f u c sec)

theorem select_family_graph (ad : AD M) (dc : DC M) {H : M.obj}
    (f : MapsDegrees M H) (u : OnCone (Raises (pull M H)))
    (c : Cofinal (Source (pull M H))) (d : BiRegion M L)
    (sec : ∀ b, ∃ B, Coordinates B ∧ L b B) :
    ∃ i v, Selected (InCollection (pull M H) (Eligible L) i) v :=
  select_family ad dc (pull_degree f) u c d sec

theorem decode_unique {b' B' t' : Real M} (p : Coordinates B) (q : Coordinates B')
    (e : present b B t = present b' B' t') : b = b' ∧ B = B' ∧ t = t' := by
  obtain ⟨a,h⟩ := Listing.Lottery.join_inj e
  have v := canonical_name q t'
  rw [←h] at v
  exact ⟨a,name_unique p q (canonical_name p t) v,(Listing.Lottery.join_inj h).1⟩

theorem selected_random {i : N M} {v : Real M → Real M}
    (h : Selected (InCollection F (Eligible L) i) v) (x : Real M) :
    ∃ b B t m r, v x = present b B t ∧ L b B ∧ F (v x) = degree r ∧
      Minimum (K b (Names B)) m ∧ MartinLof x m ∧ ConditionP b B m t r i := by
  obtain ⟨r,s,b,B,t,m,e,l,u,p⟩ := h.member x
  have g := h.above x
  rw [e] at g
  exact ⟨b,B,t,m,r,e,l,s,u,random_down g p.2.1,p⟩

end FirstJump.Internal.Shifted
