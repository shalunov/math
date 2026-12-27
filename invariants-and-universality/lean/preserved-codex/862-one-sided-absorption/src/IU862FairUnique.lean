import IU862Fair
import IU862LawCode
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

open IU822Internal IU822Internal.DiagProb
local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus


theorem twoPower_unique_native {n : N M} {a b : M.obj}
    (p : twoPower n.v a) (q : twoPower n.v b) : a = b := by
  obtain ⟨_,_,m,f,Y,o,j,_,h,z,t,x,u,s⟩ := p
  obtain ⟨_,_,m',g,Z,o',j',_,h',z',t',x',u',s'⟩ := q
  obtain rfl := zero_iff.mp z
  obtain rfl := zero_iff.mp z'
  obtain rfl := succ_iff.mp t
  obtain rfl := succ_iff.mp t'
  have F := graph_iff.mp h
  have G := graph_iff.mp h'
  have e (k : N M) : k ≤ n → IU823FO.read M f k.v = IU823FO.read M g k.v := by
    apply D.ind (r := fun i => i ≤ n → IU823FO.read M f i.v = IU823FO.read M g i.v) _ _ _ k
    · have i := Num.norm (V.root M)
      exact (i.le (Num.const n)).imp (((V.const f).rd i.v).eq ((V.const g).rd i.v))
    · exact fun _ => ((app_read F).mp x).2.symm.trans ((app_read G).mp x').2
    · intro i ih l
      have y := Sle.mp l
      obtain ⟨r,c,d,sr,v,w,k⟩ := s _ y
      obtain ⟨r',c',d',sr',v',w',k'⟩ := s' _ y
      obtain rfl := succ_iff.mp sr
      obtain rfl := succ_iff.mp sr'
      have cc := ((app_read F).mp v).2.trans ((ih (.inr y)).trans ((app_read G).mp v').2.symm)
      subst c'
      exact ((app_read F).mp w).2.symm.trans
        ((zf_add_unique (native_zf M) k k').trans ((app_read G).mp w').2)
  exact ((app_read F).mp u).2.trans ((e n (refl n)).trans ((app_read G).mp u').2.symm)

theorem native_fair_cylinder {μ : M.obj} (p : NativeFair M μ) (n : N M) (r : Real M) :
    ∃ k, twoPower n.v k ∧
      rationalValue (liftCut M (IU823FO.read M μ (TapeCylinder M n r))) (1 : N M).v k := by
  obtain ⟨A,v,o,t,k,c,e,z,s,u,h⟩ := p.2.2 _ _ (encode_binary r) (nat_iff.mpr n.ok)
  obtain rfl := zero_iff.mp z
  obtain rfl := succ_iff.mp s
  have a : A = liftSet M (TapeCylinder M n r) :=
    M.ext _ _ (fun x => (c x).trans (liftSet_cylinder r n x).symm)
  have g : M.mem A (translatedFamily M) := a.symm ▸ translated_lift (native_borel_cylinder n r)
  rw [(lawLift_app μ g v).mp e,pull_cylinder c] at h
  exact ⟨k,u,h⟩

theorem native_fair_unique {μ ν : M.obj} (p : NativeFair M μ) (q : NativeFair M ν) : μ = ν := by
  apply probability_eq_of_cylinders p.1 q.1
  intro n r
  obtain ⟨i,h,a⟩ := native_fair_cylinder p n r
  obtain ⟨j,k,b⟩ := native_fair_cylinder q n r
  obtain rfl := twoPower_unique_native h k
  have c := native_borel_cylinder n r
  exact liftCut_inj (p.1.1.2 _ c) (q.1.1.2 _ c) (Budget.rational_unique (native_zf M) a b)

theorem native_fair_existsUnique (ad : AD M) : ∃! μ, NativeFair M μ := by
  obtain ⟨μ,m⟩ := native_fair_exists ad
  exact ⟨μ,m,fun _ q => native_fair_unique q m⟩

theorem shiftedLaw_congr {μ ν : M.obj} {a b : Real M} (h : degree a = degree b)
    (p : NativeFair M μ) (q : NativeFair M ν) : shiftedLaw a μ = shiftedLaw b ν := by
  obtain rfl := native_fair_unique p q
  apply M.ext
  intro A
  simp only [shiftedLaw_spec,←join_degree_spec,h]

/-- Use the native degree join to index all translates by degrees.
No simultaneous choice of tape representatives is involved. -/
def shiftAtDegree (M : Model.{u}) (μ d : M.obj) :=
  collect M (fun A => M.sub A (Deg M) ∧ ∃ B, M.mem B (ActualBorel M) ∧
    IU823FO.read M μ B = CutOne M ∧
    ∀ x : Real M, M.mem x.v B → M.mem (JoinDegree M d (degree x)) A)

theorem shiftAtDegree_spec (μ d A : M.obj) :
    M.mem A (shiftAtDegree M μ d) ↔ M.sub A (Deg M) ∧ ∃ B, M.mem B (ActualBorel M) ∧
    IU823FO.read M μ B = CutOne M ∧
    ∀ x : Real M, M.mem x.v B → M.mem (JoinDegree M d (degree x)) A := by
  apply collect_spec
  have t : D (base M) (fun E => ∃ B, M.mem B (ActualBorel M) ∧ IU823FO.read M μ B = CutOne M ∧
      ∀ x : Real M, M.mem x.v B → M.mem (JoinDegree M d (degree x)) E) := by
    apply D.ex
    apply D.and ((V.last _).mem (V.const _))
    apply D.and (((V.const μ).rd (V.last _)).eq (V.const _))
    apply D.allR
    have x := RV.view (V.last (base M).up)
    exact (x.v.mem (V.last (base M)).up).imp
      ((vJoinDegree (V.const d) (V.degree x)).mem (V.root M).up.up)
  obtain ⟨W,w⟩ := sep (M.power (Deg M)) t
  exact ⟨W,fun E => (w E).trans (and_congr_left' (M.power_spec _ _))⟩

theorem shiftAtDegree_tape (μ : M.obj) (a : Real M) :
    shiftAtDegree M μ (degree a) = shiftedLaw a μ := by
  apply M.ext
  intro E
  simp only [shiftAtDegree_spec,shiftedLaw_spec,join_degree_spec]

theorem vShiftAtDegree {Γ : Type u} {A : Ctx M Γ} {d : Γ → M.obj} (μ : M.obj)
    (h : V A d) : V A (fun t => shiftAtDegree M μ (d t)) := by
  apply V.spec (r := fun t W => ∀ E, M.mem E W ↔ M.sub E (Deg M) ∧ ∃ B,
    M.mem B (ActualBorel M) ∧ IU823FO.read M μ B = CutOne M ∧
    ∀ x : Real M, M.mem x.v B → M.mem (JoinDegree M (d t) (degree x)) E)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.and (dSub (V.last _) (V.const _))
    apply D.ex
    apply D.and ((V.last _).mem (V.const _))
    apply D.and (((V.const μ).rd (V.last _)).eq (V.const _))
    apply D.allR
    have x := RV.view (V.last A.up.up.up)
    exact (x.v.mem (V.last A.up.up).up).imp
      ((vJoinDegree h.up.up.up.up (V.degree x)).mem (V.last A.up).up.up)
  · exact fun t W => ⟨fun e => M.ext _ _ fun x => (e x).trans (shiftAtDegree_spec μ _ _).symm,
      fun e => e.symm ▸ shiftAtDegree_spec μ _⟩

def shiftFamily (M : Model.{u}) (μ : M.obj) :=
  InternalGraph M (Deg M) (shiftAtDegree M μ)

theorem shiftFamily_graph (μ : M.obj) :
    GraphOn M (Deg M) (shiftFamily M μ) (shiftAtDegree M μ) :=
  internal_graph_spec (vShiftAtDegree μ (V.root M))

theorem shiftFamily_maps (μ : M.obj) :
    Maps M (Deg M) (M.power (M.power (Deg M))) (shiftFamily M μ) :=
  maps_of_graph (shiftFamily_graph μ) (fun d _ => (M.power_spec _ _).mpr
    (fun A h => (M.power_spec _ _).mpr ((shiftAtDegree_spec μ d A).mp h).1))

theorem shiftFamily_read (μ : M.obj) (a : Real M) :
    IU823FO.read M (shiftFamily M μ) (degree a) = shiftedLaw a μ :=
  (at_read (shiftFamily_graph μ) ((deg_spec _).mpr ⟨a,rfl⟩)).trans (shiftAtDegree_tape μ a)

theorem fair_shift_family (ad : AD M) :
    ∃! F, Maps M (Deg M) (M.power (M.power (Deg M))) F ∧
      ∀ μ, NativeFair M μ → ∀ a : Real M,
        IU823FO.read M F (degree a) = shiftedLaw a μ ∧
        ∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν (IU823FO.read M F (degree a)) := by
  obtain ⟨μ,p⟩ := native_fair_exists ad
  refine ⟨shiftFamily M μ,⟨shiftFamily_maps μ,?_⟩,?_⟩
  · intro ρ q a
    obtain rfl := native_fair_unique p q
    rw [shiftFamily_read]
    exact ⟨rfl,shifted_representation p.1 (shiftedLaw_degree a μ)⟩
  · rintro F ⟨g,t⟩
    apply maps_eq_at g (shiftFamily_maps μ)
    intro d hd
    obtain ⟨a,rfl⟩ := (deg_spec _).mp hd
    exact (t μ p a).1.trans (shiftFamily_read μ a).symm

theorem fair_shift_existsUnique (ad : AD M) (a : Real M) :
    ∃! W, ∃ μ, NativeFair M μ ∧ W = shiftedLaw a μ := by
  obtain ⟨μ,p⟩ := native_fair_exists ad
  refine ⟨shiftedLaw a μ,⟨μ,p,rfl⟩,?_⟩
  rintro W ⟨ν,q,rfl⟩
  exact shiftedLaw_congr rfl q p

end IU862.Native.Bridge
end
