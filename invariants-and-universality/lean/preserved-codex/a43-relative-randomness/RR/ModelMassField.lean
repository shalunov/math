import RR.ModelRadius
import RR.ModelPull

/-! Coding a finite batch of fair open laws, including the empty batch.
The row (j,e) of U is the event for the e-th law at scale j. Only open
charges at internal horizons enter the definition of the maximum. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Radius
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i j k : Γ → N M}
variable {U I X : Real M} {l v n m a b j₀ : N M}

def Attained (U : Real M) (l j p a : N M) :=
  a = 0 ∨ ∃ e, e < l ∧ ∃ n, Reaches U (cp j e) p a n

def Ceiling (U : Real M) (l j p b : N M) :=
  ∀ e, e < l → ∀ n, stretch (charge U (cp j e) n) p ≤ stretch b n

def Encloses (U : Real M) (l v n j a : N M) :=
  Attained U l j (plus v (ev n)) a ∧ Ceiling U l j (plus v (ev n)) (plus a (S 1))

theorem attainedD (u : RV A x) (l : N M) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Attained (x z) l (i z) (j z) (k z)) := by
  apply D.or (c.eq (Num.const 0))
  apply D.exN
  let e := Num.norm (V.last A)
  apply D.and (e.lt (Num.const _))
  apply D.exN
  exact reachesD u.up.up (a.up.up.cp e.up) b.up.up c.up.up (Num.norm (V.last _))

theorem ceilingD (u : RV A x) (l : N M) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Ceiling (x z) l (i z) (j z) (k z)) := by
  apply D.allN
  let e := Num.norm (V.last A)
  apply D.imp (e.lt (Num.const _))
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact (stretchD (chargeD u.up.up (a.up.up.cp e.up) n) b.up.up).le (stretchD c.up.up n)

theorem enclosesD (u : RV A x) (l v : N M) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Encloses (x z) l v (i z) (j z) (k z)) :=
  let p := (Num.const v).add (a.add a)
  (attainedD u l b p c).and (ceilingD u l b p (c.add (Num.const _)))

def massCode (l v : N M) (U : Real M) :=
  tape (fun t => if Encloses U l v (lo (lo t)) (hi (lo t)) (hi t) then 1 else 0)

theorem massD (l v : N M) (d : RV A x) : RV A (fun z => massCode l v (x z)) := by
  apply FnV.tape
  let h := Num.norm (V.last A)
  exact Num.cond (enclosesD d.up l v h.lo.lo h.lo.hi h.hi) (Num.const _) (Num.const _)

theorem mass_field (l v : N M) : Field (fun U => (massCode l v U).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega)
    ((V.root M).ord (massD l v (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (massCode l v (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.v,(M.power_spec _ _).mpr X.sub,by rw [view_eq]⟩

theorem mass_spec (l v : N M) (U : Real M) (n j a : N M) :
    Box (massCode l v U) n j a ↔ Encloses U l v n j a := by
  let t := Num.norm (V.root M)
  have d : Inside (fun w => if Encloses U l v (lo (lo w)) (hi (lo w)) (hi w)
      then (1 : N M) else 0) :=
    graph_exists (Num.cond (enclosesD (RV.const U) l v t.lo.lo t.lo.hi t.hi)
      (Num.const _) (Num.const _))
  rw [Box,massCode,d.bit_tape]
  by_cases u : Encloses U l v n j a <;> simp [u,Ne.symm nz]

theorem mass_complete (l v : N M) (U : Real M) : Complete (massCode l v U) := by
  intro n j
  let p := plus v (ev n)
  have d : LocalPred M (Attained U l j p) :=
    fun i => attainedD (RV.const _) l (Num.const _) (Num.const _) i
  have b : Bounded (Attained U l j p) := by
    refine ⟨S (pow p),?_⟩
    rintro _ (rfl|⟨_,_,_,t⟩)
    · exact ltS.mpr (zle _)
    exact ltS.mpr (reaches_le t)
  obtain ⟨c,r,z⟩ := max_index d (.inl rfl) b
  refine ⟨c,(mass_spec _ _ _ _ _ _).mpr ⟨r,fun e h i => ?_⟩⟩
  have a : stretch (charge U (cp j e) i) p ≤ stretch (S c) i :=
    (total _ _).resolve_right (fun t => z (.inr ⟨e,h,i,.inr t⟩))
  apply ll a
  apply stretch_mono
  rw [ps]
  exact monoS (leP _ _)

theorem compare_mass {p q : N M} (a₁ : Attained U l j₀ p a) (a₂ : Ceiling U l j₀ q b) :
    stretch a q ≤ stretch b p := by
  rcases a₁ with rfl|⟨e,y,n,h⟩
  · rw [zero_stretch]; exact zle _
  apply cancel_stretch (n:=n)
  rw [stretch_swap a,stretch_swap b]
  apply ll (stretch_mono _ h)
  rw [stretch_swap]
  exact stretch_mono _ (a₂ e y n)

theorem mass_coherent (l v : N M) (U : Real M) : Coherent (massCode l v U) := by
  intro n m i x y a b
  have u := compare_mass ((mass_spec _ _ _ _ _ _).mp a).1 ((mass_spec _ _ _ _ _ _).mp b).2
  rw [stretch_assoc,stretch_assoc,stretch_swap x,stretch_swap (plus y _)] at u
  exact cancel_stretch u

/-- Every member of the internal batch eventually has uniformly small
mass. The eventual cutoff may depend on the index. -/
def Vanishes (U : Real M) (l : N M) := ∀ e, e < l → ∀ b,
  ∃ j, ∀ i, j ≤ i → ∀ n, stretch (charge U (cp i e) n) b ≤ pow n

theorem common_scale (h : Vanishes U l) (v : N M) : ∃ j, Ceiling U l j v 1 := by
  let P := fun e j => ∀ i, j ≤ i → ∀ n, stretch (charge U (cp i e) n) v ≤ pow n
  have d : SeqDef M P := by
    intro Γ A i j e t
    apply D.allN
    let k := Num.norm (V.last A)
    apply D.imp (t.up.le k)
    apply D.allN
    let n := Num.norm (V.last A.up)
    exact (stretchD (chargeD (RV.const U) (k.up.cp e.up.up) n) (Num.const v)).le
      (stretchD (Num.const 1) n)
  obtain ⟨w,p⟩ := Consumer.finite_witness d l (fun i e => h _ e v)
  obtain ⟨j,z⟩ := finite_bound (f:=look w) (graph_exists (by fw)) l
  exact ⟨j,fun i e => p i e j (z i e)⟩

theorem gap_of_boxes (h : Vanishes U l) (v : N M) (d : Complete I)
    (w : ∀ n j x, Box I n j x → Box (massCode l v U) n j x) : ∃ j, Gap I j := by
  obtain ⟨j,a⟩ := common_scale h (S v)
  let n := S (S j)
  obtain ⟨x,u⟩ := d n j
  have y := compare_mass ((mass_spec _ _ _ _ _ _).mp (w _ _ _ u)).1 a
  rw [stretch_s,← stretch_add,comm v (ev n),stretch_assoc] at y
  have e : plus x x ≤ pow (ev n) := cancel_stretch y
  have g : plus (S (1:N M)) (S 1) < pow (ev n) := by
    have t : S (S 0) < ev n := by
      rw [show n = S (S j) from rfl,evS,evS]
      exact ss.mpr (ss.mpr (ltS.mpr (zle _)))
    have y := pow_mono (Sle.mpr t)
    apply tll _ y
    simp only [pow,stretch_s,stretch_zero,show (1:N M) = S 0 from rfl,ps,p0]
    exact ss.mpr (ss.mpr (ss.mpr (ss.mpr (ltS.mpr (zle _)))))
  refine ⟨j,n,x,trans (next _) (next _),u,?_⟩
  apply (split_lt _ _).resolve_right
  intro z
  have k := sum_mono z z
  rw [add_swap] at k
  have r := drop_add (ll k (monoL _ e))
  exact nlt r g

theorem mass_gap (h : Vanishes U l) (v : N M) : ∃ j, Gap (massCode l v U) j :=
  gap_of_boxes h v (mass_complete _ _ _) (fun _ _ _ => id)

theorem batch_radius (h : Vanishes U l) (v : N M) :
    let I := massCode l v U
    CutAt I v 0 0 0 ∧ (∀ u p, CutAt I v 0 u p → ¬CutAt I v 1 u p) ∧
    (∀ x y p, x < y → CutAt I v 0 x p ∨ CutAt I v 1 y p) ∧
    ∃ j, (¬CutAt I v 0 1 j) ∧ ∃ a k, a < pow k ∧ Ceiling U l j (plus v k) a := by
  obtain ⟨b,c,d,j,⟨n,x,_,u,z⟩,t⟩ := radius_spec (mass_complete _ _ _)
    (mass_coherent _ _ _) (mass_gap h v) v
  exact ⟨b,c,d,j,t,_,_,z,((mass_spec _ _ _ _ _ _).mp u).2⟩

end RR.Internal.Radius
