import IU862Power
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem vPreim {Γ : Type u} {A : Ctx M Γ} {E : Γ → M.obj}
    (f : M.obj) (d : V A E) : V A (fun a => inv M (C M) f (E a)) := by
  apply V.spec (r := fun a t => ∀ x, M.mem x t ↔ M.mem x (C M) ∧ M.mem (read M f x) (E a))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (((V.last _).mem (V.const _)).and
      (((V.const f).rd (V.last _)).mem d.up.up))
  · exact fun a t => ⟨fun e => M.ext _ _ fun x => (e x).trans (inv_spec _ _ _ _).symm,
      fun e => e.symm ▸ inv_spec _ _ (E a)⟩

theorem preim_top {f : M.obj} (mf : Maps M (C M) (C M) f) :
    inv M (C M) f (C M) = C M :=
  M.ext _ _ fun x => (inv_spec _ _ _ x).trans ⟨And.left,fun h => ⟨h,mf.2 _ h⟩⟩

theorem preim_sequence {f G : M.obj} (mf : Maps M (C M) (C M) f) :
    ∃ H, (∀ i : N M, read M H i.v = inv M (C M) f (read M G i.v)) ∧
      inv M (C M) f (RosterUnion M G) = RosterUnion M H ∧
      ∀ S, (∀ i : N M, M.mem (inv M (C M) f (read M G i.v)) S) → Maps M M.omega S H := by
  let H := InternalGraph M M.omega (fun i => inv M (C M) f (read M G i))
  have d : GraphOn M M.omega H (fun i => inv M (C M) f (read M G i)) :=
    internal_graph_spec (vPreim f ((V.const G).rd (V.root M)))
  have e (i : N M) := at_read d i.ok
  refine ⟨H,e,?_,fun _ a => maps_of_graph d (fun i h => a ⟨i,h⟩)⟩
  apply M.ext
  intro x
  rw [inv_spec,rosterUnion_spec,rosterUnion_spec]
  apply and_congr_right
  intro hx
  rw [and_iff_right (mf.2 _ hx)]
  apply exists_congr
  intro i
  rw [e,inv_spec,and_iff_right hx]

theorem preim_borel {f : M.obj} (mf : Maps M (C M) (C M) f)
    (c : ∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E))
    {A : M.obj} (b : M.mem A (ActualBorel M)) : M.mem (inv M (C M) f A) (ActualBorel M) := by
  obtain ⟨T,t⟩ := sep (M.power (C M)) ((vPreim f (V.root M)).mem (V.const (ActualBorel M)))
  have B := actualBorel_sigma M
  apply ((t A).mp _).2
  apply ((actualBorel_spec _).mp b).2 T
  refine ⟨⟨fun x h => ((t _).mp h).1, (t _).mpr ⟨(M.power_spec _ _).mpr (fun _ h => h),
    (preim_top mf).symm ▸ B.2.1⟩, ?_, ?_⟩, fun E e =>
      (t _).mpr ⟨(M.power_spec _ _).mpr e.1,actualBorel_open (c _ e)⟩⟩
  · intro E h
    refine (t _).mpr ⟨(M.power_spec _ _).mpr (fun x hx => ((clopenDiff_spec _ _ _).mp hx).1),?_⟩
    have eq : inv M (C M) f (ClopenDiff M (C M) E) =
        ClopenDiff M (C M) (inv M (C M) f E) := by
      apply M.ext
      intro x
      rw [inv_spec,clopenDiff_spec,clopenDiff_spec,inv_spec]
      apply and_congr_right
      intro hx
      rw [and_iff_right hx,and_iff_right (mf.2 _ hx)]
    rw [eq]
    exact B.2.2.1 _ ((t _).mp h).2
  · intro G g
    obtain ⟨H,_,e,r⟩ := preim_sequence (G := G) mf
    refine (t _).mpr ⟨(M.power_spec _ _).mpr (fun x hx => ((rosterUnion_spec _ _).mp hx).1),?_⟩
    rw [e]
    exact B.2.2.2 _ (r _ (fun i => ((t _).mp (g.2 _ i.ok)).2))

theorem continuous_probability {f μ : M.obj} (mf : Maps M (C M) (C M) f)
    (c : ∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E)) (p : BorelProbability M μ) :
    ∃ ν, BorelProbability M ν ∧
      ∀ E, M.mem E (ActualBorel M) → read M ν E = read M μ (inv M (C M) f E) := by
  obtain ⟨ν,n,e⟩ := realize (ActualBorel M) (NumberCuts M) _
    ((V.const μ).rd (vPreim f (V.root M))) (fun _ h => p.1.2 _ (preim_borel mf c h))
  have B := actualBorel_sigma M
  refine ⟨ν,⟨n,?_,?_,?_⟩,e⟩
  · have eq : inv M (C M) f M.empty = M.empty :=
      M.ext _ _ fun x => (inv_spec _ _ _ _).trans
        ⟨fun h => (M.empty_spec _ h.2).elim, fun h => (M.empty_spec _ h).elim⟩
    rw [e _ (borel_empty M),eq,p.2.1]
  · rw [e _ B.2.1,preim_top mf,p.2.2.1]
  · intro G g z
    obtain ⟨H,a,k,h⟩ := preim_sequence (G := G) mf
    have m := h _ (fun i => preim_borel mf c (g.2 _ i.ok))
    have d : DisjointRoster M H := by
      intro i j l x
      rw [a,a,inv_spec,inv_spec]
      exact fun t => z i j l _ ⟨t.1.2,t.2.2⟩
    have v : Values M ν G = Values M μ H := by
      apply maps_eq_at (maps_of_graph
        (internal_graph_spec ((V.const ν).rd ((V.const G).rd (V.root M))))
        (fun _ hx => n.2 _ (g.2 _ hx))) (probability_values_maps p m)
      intro x hx
      let i : N M := ⟨x,hx⟩
      change read M (Values M ν G) i.v = read M (Values M μ H) i.v
      rw [values_read,values_read,a,e _ (g.2 _ hx)]
    rw [e _ (B.2.2.2 _ g),k,p.2.2.2 _ m d,v]

theorem vOddPart {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}
    (d : RV A x) : RV A (fun a => oddPart (x a)) := by
  apply FnV.tape
  have i := Num.norm (V.last A)
  exact d.up.bit.call (i.add i).s

theorem vEvenPart {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}
    (d : RV A x) : RV A (fun a => evenPart (x a)) := by
  apply FnV.tape
  have i := Num.norm (V.last A)
  exact d.up.bit.call (i.add i)

theorem odd_bit (x : Real M) (j : N M) : bit (oddPart x) j = bit x (S (ev j)) :=
  (join_spec (evenPart x) (oddPart x) j).2.symm.trans
    (congrArg (fun y => bit y (S (ev j))) (interleave_split x))

theorem even_bit (x : Real M) (j : N M) : bit (evenPart x) j = bit x (ev j) :=
  (join_spec (evenPart x) (oddPart x) j).1.symm.trans
    (congrArg (fun y => bit y (ev j)) (interleave_split x))

theorem parts_join (a x : Real M) :
    evenPart (join a x) = a ∧ oddPart (join a x) = x :=
  ⟨Real.by_bit (fun i => (even_bit _ _).trans (join_spec _ _ i).1),
    Real.by_bit (fun i => (odd_bit _ _).trans (join_spec _ _ i).2)⟩

theorem continuous_tape_graph {F : Real M → Real M}
    (d : RV (base M) (fun x => F (view M x)))
    (h : ∀ n : N M, ∃ m : N M, ∀ x y, TapePrefix M m x y → TapePrefix M n (F x) (F y)) :
    ∃ f, Maps M (C M) (C M) f ∧
      (∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E)) ∧
      ∀ x : Real M, read M f x.v = (F x).v := by
  obtain ⟨f,m,e⟩ := realize (C M) (C M) _ d.v
    (fun x _ => (M.power_spec _ _).mpr (F (view M x)).sub)
  have a (x : Real M) : read M f x.v = (F x).v := by
    rw [e _ ((M.power_spec _ _).mpr x.sub),view_eq]
  refine ⟨f,m,fun E o => ⟨fun x b => ((inv_spec _ _ _ x).mp b).1,?_⟩,a⟩
  intro x hx
  have xx := ((inv_spec _ _ _ _).mp hx).2
  rw [a] at xx
  obtain ⟨n,p⟩ := o.2 (F x) xx
  obtain ⟨k,t⟩ := h n
  refine ⟨k,fun y hy => (inv_spec _ _ _ _).mpr ⟨(M.power_spec _ _).mpr y.sub,?_⟩⟩
  rw [a]
  exact p _ (t _ _ hy)

theorem continuous_join (a : Real M) :
    ∃ f, Maps M (C M) (C M) f ∧
      (∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E)) ∧
      ∀ x : Real M, read M f x.v = (join a x).v := by
  apply continuous_tape_graph (F := join a) ((RV.const a).join (RV.view (V.root M)))
  intro n
  refine ⟨n,fun x y q i hi => ?_⟩
  rcases parity i with ⟨j,rfl | rfl⟩
  · exact (join_spec a x j).1.trans (join_spec a y j).1.symm
  · have l : j < n := (total n j).resolve_left (fun t =>
      nlt (ll t (ll (leP _ _) (.inr (IU823FO.next _)))) hi)
    exact (join_spec a x j).2.trans ((q j l).trans (join_spec a y j).2.symm)

theorem continuous_odd (M : Model.{u}) :
    ∃ f, Maps M (C M) (C M) f ∧
      (∀ E, ModelOpen M E → ModelOpen M (inv M (C M) f E)) ∧
      ∀ x : Real M, read M f x.v = (oddPart x).v := by
  apply continuous_tape_graph (F := oddPart) (vOddPart (RV.view (V.root M)))
  intro n
  refine ⟨ev n,fun x y q i hi => ?_⟩
  exact (odd_bit x i).trans ((q _ (evlt hi)).trans (odd_bit y i).symm)

theorem joined_closed (a : Real M) :
    ∃ E, M.mem E (ActualBorel M) ∧ ∀ x : Real M, M.mem x.v E ↔ evenPart x ≠ a := by
  obtain ⟨E,t⟩ := sep (C M) (((vEvenPart (RV.view (V.root M))).v.eq (V.const a.v)).neg)
  have e (x : Real M) : M.mem x.v E ↔ evenPart x ≠ a := by
    rw [t,view_eq,and_iff_right (show M.mem x.v (C M) from (M.power_spec _ _).mpr x.sub)]
    exact not_congr ⟨Real.ext,congrArg Real.v⟩
  refine ⟨E,actualBorel_open ⟨fun x h => ((t x).mp h).1,?_⟩,e⟩
  intro x hx
  obtain ⟨i,h⟩ := not_forall.mp (mt Real.by_bit ((e x).mp hx))
  refine ⟨S (ev i),fun y hy => (e y).mpr ?_⟩
  intro he
  apply h
  rw [even_bit,hy _ (IU823FO.next _),← even_bit,he]

/-- The actual Borel image of a Borel tape event inside the closed copy
whose even coordinates are prescribed by a. -/
theorem joined_borel (a : Real M) {B : M.obj} (b : M.mem B (ActualBorel M)) :
    ∃ E, M.mem E (ActualBorel M) ∧
      ∀ y : Real M, M.mem y.v E ↔ ∃ x : Real M, M.mem x.v B ∧ y = join a x := by
  obtain ⟨F,t,e⟩ := joined_closed a
  obtain ⟨f,m,c,q⟩ := continuous_odd M
  refine ⟨_,borel_diff_two (preim_borel m c b) t,fun y => ?_⟩
  have r : M.mem y.v (C M) := (M.power_spec _ _).mpr y.sub
  rw [clopenDiff_spec,inv_spec,q,e,and_iff_right r,not_ne_iff]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨oddPart y,h,by rw [← g,interleave_split]⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨by rw [(parts_join _ _).2]; exact h,(parts_join _ _).1⟩

/-- Probability on tapes observed after interleaving the fixed parameter a
with the random tape. The graph is defined on the original internal Borel family. -/
theorem shifted_probability (a : Real M) {μ : M.obj} (p : BorelProbability M μ) :
    ∃ ν, BorelProbability M ν ∧
      ∀ E, M.mem E (ActualBorel M) → ∃ B, M.mem B (ActualBorel M) ∧
        read M ν E = read M μ B ∧ ∀ x : Real M, M.mem x.v B ↔ M.mem (join a x).v E := by
  obtain ⟨f,m,c,q⟩ := continuous_join a
  obtain ⟨ν,n,e⟩ := continuous_probability m c p
  refine ⟨ν,n,fun E h => ⟨_,preim_borel m c h,e E h,fun x => ?_⟩⟩
  have r : M.mem x.v (C M) := (M.power_spec _ _).mpr x.sub
  rw [inv_spec,q,and_iff_right r]

def ShiftedDegreeLaw (a : Real M) (μ W : M.obj) : Prop :=
  ∀ A, M.sub A (Deg M) →
    (M.mem A W ↔ ∃ B, M.mem B (ActualBorel M) ∧ read M μ B = CutOne M ∧
      ∀ x : Real M, M.mem x.v B → M.mem (degree (join a x)) A)

theorem shifted_representation {a : Real M} {μ W : M.obj} (p : BorelProbability M μ)
    (r : ShiftedDegreeLaw a μ W) :
    ∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν W := by
  obtain ⟨ν,n,e⟩ := shifted_probability a p
  refine ⟨ν,n,fun A h => (r A h).trans ?_⟩
  constructor
  · rintro ⟨B,b,g,v⟩
    obtain ⟨E,t,j⟩ := joined_borel a b
    obtain ⟨D,d,w,k⟩ := e E t
    have eq : D = B := by
      apply M.ext
      intro x
      by_cases hx : M.mem x (C M)
      · obtain ⟨y,rfl⟩ := native_point hx
        rw [k,j]
        constructor
        · rintro ⟨z,zB,l⟩
          have yz : y = z := by
            have q := congrArg oddPart l
            rwa [(parts_join _ _).2,(parts_join _ _).2] at q
          exact yz.symm ▸ zB
        · exact fun yB => ⟨y,yB,rfl⟩
      · exact ⟨fun u => (hx (((actualBorel_spec _).mp d).1 _ u)).elim,
          fun u => (hx (((actualBorel_spec _).mp b).1 _ u)).elim⟩
    refine ⟨E,t,by rw [w,eq,g],fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (j _).mp hy
    exact v _ hx
  · rintro ⟨E,t,g,v⟩
    obtain ⟨B,b,w,k⟩ := e E t
    exact ⟨B,b,w.symm.trans g,fun x hx => v _ ((k x).mp hx)⟩

/-- For the fair law the probability is specified by the original same-model
fairCoin predicate on its graph-and-rational-cut translation. The shift
argument above works for every prescribed probability. -/
def NativeFair (M : Model.{u}) (μ : M.obj) : Prop :=
  BorelProbability M μ ∧ IU822Internal.fairCoin (lawLift M (translatedFamily M) μ)

theorem shifted_power_chain {μ W L T : M.obj} {a : Real M} (ad : AD M) (l : Ultra M (Deg M) L)
    (m : Martin M L) (w : Ultra M (Deg M) W) (t : TensorLaw M (Deg M) (Deg M) W L T)
    (p : BorelProbability M μ) (r : ShiftedDegreeLaw a μ W) :
    ∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν W ∧
    Ultra M (Arrays M M.omega) (powerLaw M ν) ∧
    (Projects M (Deg M) L (Deg M) W ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
    ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
      Projects M (Deg M) L (Arrays M M.omega) (powerLaw M ν)) := by
  obtain ⟨ν,n,e⟩ := shifted_representation p r
  exact ⟨ν,n,e,represented_power_chain ad l m w t n e⟩

/-- The degree law as an actual object obtained by Separation. -/
def shiftedLaw (a : Real M) (μ : M.obj) :=
  collect M (fun A => M.sub A (Deg M) ∧ ∃ B, M.mem B (ActualBorel M) ∧ read M μ B = CutOne M ∧
    ∀ x : Real M, M.mem x.v B → M.mem (degree (join a x)) A)

theorem shiftedLaw_spec (a : Real M) (μ A : M.obj) :
    M.mem A (shiftedLaw a μ) ↔ M.sub A (Deg M) ∧ ∃ B, M.mem B (ActualBorel M) ∧
      read M μ B = CutOne M ∧ ∀ x : Real M, M.mem x.v B → M.mem (degree (join a x)) A := by
  apply collect_spec
  have d : D (base M) (fun E => ∃ B, M.mem B (ActualBorel M) ∧ read M μ B = CutOne M ∧
      ∀ x : Real M, M.mem x.v B → M.mem (degree (join a x)) E) := by
    apply D.ex
    apply D.and ((V.last _).mem (V.const _))
    apply D.and (((V.const μ).rd (V.last _)).eq (V.const _))
    apply D.allR
    have x := RV.view (V.last (base M).up)
    exact (x.v.mem (V.last (base M)).up).imp
      ((V.degree ((RV.const a).join x)).mem (V.root M).up.up)
  obtain ⟨W,w⟩ := sep (M.power (Deg M)) d
  exact ⟨W,fun E => (w E).trans (and_congr_left' (M.power_spec _ _))⟩

theorem shiftedLaw_degree (a : Real M) (μ : M.obj) : ShiftedDegreeLaw a μ (shiftedLaw a μ) :=
  fun A h => (shiftedLaw_spec a μ A).trans (and_iff_right h)

theorem fair_shift_power_chain {μ L T : M.obj} (a : Real M) (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (p : NativeFair M μ)
    (w : Ultra M (Deg M) (shiftedLaw a μ))
    (t : TensorLaw M (Deg M) (Deg M) (shiftedLaw a μ) L T) :
    ∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν (shiftedLaw a μ) ∧
    Ultra M (Arrays M M.omega) (powerLaw M ν) ∧
    (Projects M (Deg M) L (Deg M) (shiftedLaw a μ) ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
    ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
      Projects M (Deg M) L (Arrays M M.omega) (powerLaw M ν)) :=
  shifted_power_chain ad l m w t p.1 (shiftedLaw_degree a μ)

end IU862.Native.Bridge
end
