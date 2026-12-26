import AltRun
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


variable {f g : Raw K}

def first (s : Schedule f g) (j : J) (x : R M) :=
  if h : ∃ n, s.u (j,n) x then h.choose else 0

theorem first_eq (s : Schedule f g) {j : J} {n : ℕ} {x : R M}
    (h : s.u (j,n) x) : first s j x = n := by
  have a : ∃ i, s.u (j,i) x := ⟨n,h⟩
  rw [first,dite_eq_left a]
  exact s.du _ _ _ _ a.choose_spec h

theorem dfirst (s : Schedule f g) :
    Num (K.box.prod (Re Z)) (fun a => first s a.1 a.2) := by
  let A := K.box.prod (Re Z)
  have t := s.hu.comp (B:=A.prod (N Z)) (r:=fun a => ((a.1.1,a.2),a.1.2))
    ((((V.fst K.box (Re Z)).up (N Z)).pairing (V.snd A (N Z))).pairing
      ((V.snd K.box (Re Z)).up (N Z)))
  apply Num.of_def
  apply (t.or (((D.some (N Z) t).not.up (N Z)).and ((Num.last A).eq (Num.const 0)))).congr
  rintro ⟨⟨j,x⟩,n⟩
  change (s.u (j,n) x ∨ ((¬ ∃ i, s.u (j,i) x) ∧ n = 0)) ↔ n = first s j x
  constructor
  · rintro (h|⟨h,e⟩)
    · exact (first_eq s h).symm
    · rwa [first,dite_eq_right h]
  · rintro rfl
    by_cases h : ∃ i, s.u (j,i) x
    · exact .inl (by rw [first,dite_eq_left h]; exact h.choose_spec)
    · exact .inr ⟨h,by rw [first,dite_eq_right h]⟩

def mate (s : Schedule f g) : Raw K where
  get j x := route Z (first s j x) (f.get j x)
  graph := vroute (A:=K.box.prod (Re Z)) (x:=fun p => f.get p.1 p.2) (dfirst s) f.graph

theorem mate_deg (s : Schedule f g) (j : J) (x : R M) :
    deg M ((mate s).get j x).val = deg M (f.get j x).val := route_deg _ _ _

theorem on_index {u : J × ℕ → R M → Prop} (d : Pred (times K) u) (j : J) :
    Pred (N Z) (fun i x => u (j,i) x) :=
  d.comp (B:=(N Z).prod (Re Z)) (r:=fun p => ((j,p.1),p.2))
    (((V.const (K.box.mem j)).pairing (V.fst (N Z) (Re Z))).pairing (V.snd _ _))

theorem accepted {u : ℕ → R M → Prop} (d : Pred (N Z) u) :
    D (Re Z) (fun x => ∃ n, u n x) :=
  D.some (N Z) (d.comp (B:=(Re Z).prod (N Z)) (r:=Prod.swap)
    ((V.snd (Re Z) (N Z)).pairing (V.fst _ _)))

theorem accepted_rate (T : Splitting Z) {u : ℕ → R M → Prop} (d : Pred (N Z) u)
    (du : ∀ i j x, u i x → u j x → i = j) {p : R M → Prop} (dp : D (Re Z) p) :
    mass (fun x => (∃ n, u n x) ∧ p x) = ∑' n, mass (fun x => u n x ∧ p x) := by
  rw [mass_ext (q:=fun x => ∃ n, u n x ∧ p x) (fun x => exists_and_right.symm)]
  exact T.series (p:=fun n x => u n x ∧ p x)
    (d.and (dp.comp (B:=(N Z).prod (Re Z)) (r:=Prod.snd) (V.snd _ _)))
    (fun i j x h k => du i j x h.1 k.1)

theorem all_pieces (T : Splitting Z) (s : Schedule f g) (j : J) :
    Same (Z:=Z) ((mate s).get j) (g.get j) (fun x => ∃ n, s.u (j,n) x) (fun y => ∃ n, s.v (j,n) y) := by
  intro p dp
  rw [accepted_rate T (on_index s.hu j) (s.du j) (vtest (f:=(mate s).get j) ((mate s).slice j) dp),
    accepted_rate T (on_index s.hv j) (s.dv j) (vtest (f:=g.get j) (g.slice j) dp)]
  apply tsum_congr
  intro n
  refine (mass_ext ?_).trans (s.rates j n p dp)
  intro x
  apply and_congr_right
  intro h
  change p (route Z (first s j x) (f.get j x)) ↔ _
  rw [first_eq s h]

theorem fill (T : Splitting Z) (B : BorelAccuracy Z)
    {a p : R M → Prop} (da : D (Re Z) a) (dp : D (Re Z) p)
    (h : ∀ x, ¬ a x → p x) (e : mass p = mass (fun x => a x ∧ p x)) : Full a := by
  have t := T.add (da.and dp) da.not (fun _ i j => j i.1)
  have d : ∀ x, ((a x ∧ p x) ∨ ¬ a x) ↔ p x := by
    intro x
    exact ⟨fun k => k.elim And.right (h x),fun k => or_iff_not_imp_right.mpr
      (fun w => ⟨Classical.byContradiction w,k⟩)⟩
  rw [mass_ext d,e] at t
  have z := congrArg ENNReal.toReal t
  rw [ENNReal.toReal_add (mass_fin B (da.and dp)) (mass_fin B da.not)] at z
  have v := (ENNReal.toReal_eq_zero_iff _).mp (add_eq_left.mp z.symm)
  exact ((mass_null B da.not).mp (v.resolve_right (mass_fin B da.not))).mono
    fun _ k => Classical.byContradiction k

theorem saturated_residual (T : Splitting Z) (B : BorelAccuracy Z)
    (s : Schedule f g) (e : Margins f g) (j : J) :
    Full (fun x => ∃ i, s.u (j,i) x) ∧ Full (fun y => ∃ i, s.v (j,i) y) := by
  let a (x : R M) := ∃ n, s.u (j,n) x
  let b (y : R M) := ∃ n, s.v (j,n) y
  have da : D (Re Z) a := accepted (on_index s.hu j)
  have db : D (Re Z) b := accepted (on_index s.hv j)
  let p (r : R M) := ∃ x, ¬ a x ∧ deg M (f.get j x).val = deg M r.val
  have d := da.not.comp (B:=(Re Z).prod (Re Z)) (r:=Prod.snd) (V.snd _ _)
  have l := (V.degree (x:=f.get j) (f.slice j)).comp (B:=(Re Z).prod (Re Z)) (r:=Prod.snd) (V.snd _ _)
  have r := (V.degree (x:=id) (V.self (Re Z))).up (Re Z)
  have dp : D (Re Z) p := D.some (Re Z) (d.and (l.eq r))
  have inv : ∀ x y, deg M x.val = deg M y.val → (p x ↔ p y) :=
    fun x y h => by unfold p; rw [h]
  have fst (x : R M) : p ((mate s).get j x) ↔ p (f.get j x) := inv _ _ (mate_deg _ _ _)
  have snd (y : R M) : p (g.get j y) → b y := by
    rintro ⟨x,hx,eq⟩
    exact Classical.byContradiction (fun hy => s.sep j x y hx hy eq)
  have left : Full a := by
    refine fill T B da (vtest (f:=(mate s).get j) ((mate s).slice j) dp)
      (fun x h => (fst x).mpr ⟨x,h,rfl⟩) ?_
    exact (mass_ext fst).trans ((e j p dp inv).trans ((mass_ext fun y =>
      (and_iff_right_of_imp (snd y)).symm).trans (all_pieces T s j p dp).symm))
  refine ⟨left,fill T B db (all_coded Z) (fun _ _ => trivial) ?_⟩
  exact (mass_congr_full Z (p:=fun _ => True) (q:=fun x => a x ∧ True)
    (left.mono (fun _ h => (and_iff_right h).symm))).trans
    (all_pieces T s j (fun _ => True) (all_coded Z))

def EqualRaw (f g : Raw K) := ∀ j (p : R M → Prop), D (Re Z) p →
  mass (fun x => p (f.get j x)) = mass (fun x => p (g.get j x))

theorem matched (T : Splitting Z) (B : BorelAccuracy Z)
    (s : Schedule f g) (e : Margins f g) : EqualRaw (mate s) g := by
  intro j p dp
  obtain ⟨ha,hb⟩ := saturated_residual T B s e j
  refine (mass_congr_full Z (ha.mono (fun _ h => (and_iff_right h).symm))).trans ?_
  exact (all_pieces T s j p dp).trans (mass_congr_full Z (hb.mono (fun _ h => and_iff_right h)))

end IU223.Alt
