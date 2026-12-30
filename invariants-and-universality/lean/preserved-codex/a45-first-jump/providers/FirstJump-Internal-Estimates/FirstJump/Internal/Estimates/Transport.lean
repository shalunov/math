import FirstJump.Internal.Estimates.Pair

/-! Pullback for pair cylinders. Neither the two input observations nor
the finite decoder need have a standard number of bits. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing
variable {R U B b : N M} {cr : Coins R} {cu : Coins U} {cm : Coins B}
   {T : Real M → Real M} {D : Real M → Prop} {v : Real M → N M}
   {a : Dyad M} {H : N M → N M → N M}

theorem Decoder.transfer (h : Decoder cr cm T D v) (law : Marginal T a)
    (u s : N M) (g : Matrix H)
    (cost : stretch (norm₁ B u H) (plus a.num b) ≤ pow (plus cm.width s)) :
    stretch (norm₁ R u (env cr D v H)) b ≤ pow (plus cr.width s) := by
  have w : Matrix (env cr D v H) := g.env' cr h.region h.measured
  have d := Matrix.total (f:=fun i j => env cr D v H j i) w.flip R
  have e := Matrix.total (f:=fun i j => H j i) g.flip B
  have z : stretch (norm₁ R u (env cr D v H)) (plus cm.width a.exp) ≤
      times (stretch a.num cr.width) (norm₁ B u H) := by
    unfold norm₁
    rw [←sigma_stretch d,←sigma_times _ e]
    refine sigma_mono ?_ ?_ ?_
    · exact graph_exists (stretchD ((FnV.fixed d).call (Num.norm (V.root M))) (Num.const _))
    · exact graph_exists (timesD (Num.const _) ((FnV.fixed e).call (Num.norm (V.root M))))
    exact fun j _ => h.integrate (h.marginal law) (Matrix.row (f:=fun i j => H j i) g.flip j)
  have t := normalize (j:=1) (s:=s) z cost
  rw [times_one,comm a.num b,stretch_assoc] at t
  have p := ll t (stretch_mono _ (le_of_lt (Dyad.larger a.num)))
  rw [pow,stretch_swap 1] at p
  exact cancel_stretch p

def PairLocal (m k : N M) (E : Real M → Real M → Prop) :=
  ∀ x y x' y', Agree x x' m → Agree y y' k → E x y → E x' y'

def PairRegion (M : Model.{u}) (E : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}, RV A x → RV A y →
    IU823FO.D A (fun z => E (x z) (y z))

def dual (E : Real M → Real M → Prop) (x : Real M) := E (lane 0 x) (lane 1 x)

variable {E : Real M → Real M → Prop}

theorem dual_region (d : PairRegion M E) : Region M (dual E) :=
  fun x => d (laneD (Num.const _) x) (laneD (Num.const _) x)

def observe (cr : Coins R) (cu : Coins U) (g : Lottery.Grid 1 U)
    (E : Real M → Real M → Prop) (s j : N M) :=
  E (point cr j) (point cu (g.get s 0))

theorem observeD (cr : Coins R) (cu : Coins U) (g : Lottery.Grid 1 U)
    (d : PairRegion M E) : SeqDef M (observe cr cu g E) :=
  fun s j => d (pointD cr j) (pointD cu (g.getD s (Num.const _)))

theorem observe_reads (g : Lottery.Grid 1 U) (l : PairLocal cr.width cu.width E) :
    readings cr cu g (observe cr cu g E) (dual E) := by
  intro s j y _ _ z
  have r : Grid.digit cr (lane 0 y) = j := z.1
  have w : Grid.digit cu (lane 1 y) = g.get s 0 := z.2 0 (ltS.mpr (refl _))
  unfold observe dual
  rw [←r,←w]
  have f := point_eq cr (lane 0 y)
  have t := point_eq cu (lane 1 y)
  exact ⟨l _ _ _ _ (fun i a => (f i a).symm) (fun i a => (t i a).symm),l _ _ _ _ f t⟩

def realized (D : Real M → Prop) (cm : Coins B) (v : Real M → N M)
    (E : Real M → Real M → Prop) (r u : Real M) := D r ∧ E (point cm (v r)) u

theorem Decoder.realize (h : Decoder cr cm T D v) (law : Marginal T a)
    (d : PairRegion M E) (l : PairLocal cm.width cu.width E)
    (p : Thin (dual E) (plus a.num b)) :
    Thin (dual (realized D cm v E)) b := by
  obtain ⟨g⟩ := has_grid (M:=M) 1 U
  have u : PairRegion M (realized D cm v E) :=
    fun r y => (h.region r).and (d (pointD cm (h.measured r)) y)
  have t : PairLocal cr.width cu.width (realized D cm v E) := by
    rintro r y r' y' e f ⟨k,w⟩
    refine ⟨h.localD _ _ e k,?_⟩
    rw [←h.window _ _ e]
    exact l _ _ _ _ (fun _ _ => rfl) f w
  have w := ((observe_reads g l).charge (observeD _ _ _ d) (dual_region d)).mp p
  apply ((observe_reads g t).charge (observeD _ _ _ u) (dual_region u)).mpr
  have eq : bits (observe cr cu g (realized D cm v E)) =
      env cr D v (bits (observe cm cu g E)) := by
    funext i j
    unfold bits observe realized env
    by_cases r : D (point cr i) <;> simp [r]
  rw [eq]
  have G : Matrix (bits (observe cm cu g E)) :=
    fun i j => Num.cond (observeD cm cu g d j i) (Num.const _) (Num.const _)
  exact h.transfer law _ _ G w

end FirstJump.Internal.Estimates
