import IU222StoppingCells
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {D₀ L R T : Real M → Prop} {Y : Real M → Real M} {a b c d : N M}

def MeasuredBy (D₀ : Real M → Prop) (Y : Real M → Real M) (T : Real M → Prop) :=
  (∀ r, T r → D₀ r) ∧ ∀ r s, D₀ r → D₀ s → Y r = Y s → (T r ↔ T s)

/-- A tested comparison which holds at arbitrarily late observation
prefixes holds on any internal observation event on which it recurs.
The first qualifying cells form a disjoint cover of the prefix test.
The test itself is approximated in the actual law. -/
theorem returns_weigh (ad : AD M) (p : Region M D₀) (l : Region M L) (q : Region M R)
    (y : SignalD M Y) (s : Region M T) (u : MeasuredBy D₀ Y T)
    (h : ∀ r, T r → Returns D₀ L R Y a b r) : Weigh T L R a b := by
  let J := fun r => if T r then (1 : N M) else 0
  have j : IndexD M J := fun r => Num.cond (s r) (Num.const _) (Num.const _)
  apply weigh_approx l q s
  intro k
  obtain ⟨t,v⟩ := prefix_table ad p y j (fun r z e g eq => by
    unfold J; rw [u.2 r z e g eq]) k
  let H := Stopped D₀ L R Y a b t
  have m : ChoiceDef M H := stoppedD p l q y a b t
  have g : Region M (fun r => ∃ w, H w r) := by
    intro Γ A r w
    exact D.exN (m (Num.norm (V.last _)) w.up)
  refine ⟨_,g,weigh_union ad l q m (fun _ => stopped_weigh l _ _ _ _ _ _ _)
    (fun _ _ _ => stopped_disjoint),v.sub ?_⟩
  intro r bad
  by_cases z : T r
  · refine ⟨u.1 r z,fun e => bad ⟨fun _ => z,fun _ => ?_⟩⟩
    apply reaches_stop p l q y (u.1 r z) _ (h _ z)
    rw [e]; exact ite_eq_left z
  obtain ⟨w,a⟩ : ∃ w, H w r := not_not.mp (fun e => bad (iff_of_false e z))
  refine ⟨a.1.1,fun e => ?_⟩
  have eq : J r = 0 := ite_eq_right z
  exact nz (a.2.2.1.symm.trans (e.trans eq))

theorem returns_same {r s : Real M} (e : Y r = Y s) :
    Returns D₀ L R Y a b r ↔ Returns D₀ L R Y a b s := by
  simp only [Returns,visit,e]

theorem squeeze_null (p : Region M L) (_q : Region M R)
    (h : MassLE L R a b) (v : MassLE R L c d)
    (z : weighted b d < weighted a c) : Vanishes L := by
  apply byContradiction
  intro y
  obtain ⟨m,t⟩ := units_grow p y 0 (plus (weighted b d) (weighted b c))
  let k := plus 0 m
  have g := wt_monoR c (massLE_def.mp h k)
  have w := wt_monoR b (massLE_def.mp v k)
  rw [← wt_assoc b c] at w
  rw [weighted_s b,wt_add c,← wt_assoc c a,wt_comm c a,← wt_assoc c b,wt_comm c b] at g
  rw [← wt_assoc b d,weighted_s] at w
  have e := ll g (monoL _ w)
  have f := ll (wt_monoL (units L k) (Sle.mpr z)) e
  rw [wt_s,add_assoc] at f
  exact nlt f (strictR _ t)

theorem returns_exclusive (ad : AD M) (p : Region M D₀) (l : Region M L)
    (q : Region M R) (y : SignalD M Y) (z : weighted b d < weighted a c) :
    Vanishes (fun r => (D₀ r ∧ Returns D₀ L R Y a b r ∧ Returns D₀ R L Y c d r) ∧ L r) := by
  let S := fun r => D₀ r ∧ Returns D₀ L R Y a b r ∧ Returns D₀ R L Y c d r
  have s : Region M S := fun r =>
    (p r).and ((returnsD p l q y a b r).and (returnsD p q l y c d r))
  have t : MeasuredBy D₀ Y S :=
    ⟨fun _ => And.left,fun _ _ v w e => and_congr (iff_of_true v w)
      (and_congr (returns_same e) (returns_same e))⟩
  exact squeeze_null (fun r => (s r).and (l r)) (fun r => (s r).and (q r))
    (returns_weigh ad p l q y s t (fun _ u => u.2.1))
    (returns_weigh ad p q l y s t (fun _ u => u.2.2)) z

end IU222FO.Decode
