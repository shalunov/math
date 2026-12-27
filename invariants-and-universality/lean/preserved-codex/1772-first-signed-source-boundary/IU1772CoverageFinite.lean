import IU1772CoverageEscape
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! A simultaneous decision can always be made for any finite set
of old marks. This does not equate finiteness with SmallIn M n. -/

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (hv : V ∈ M)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "U₀" => lifted W P Q₀ n t V
local notation "s₀" => stageInput W P Q₀ hn ht hk hv

variable (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
include hd dn hi reg

theorem add_target (v : (A₀).Conditions) (hz : z ∈ t) :
    ∃ u : (A₀).Conditions, (A₀).le u v ∧
      ∃ p a f, u.val = pair p (pair a f) ∧ z ∈ a := by
  obtain ⟨p,hp,a,f,ha,ev⟩ := decompose W P hn ht hy v.property
  obtain ⟨b,g,hb,ind,gg⟩ := grow W hd dn hi hn reg ht hy hz ha
  obtain ⟨_,am,_,fm,_⟩ := (first_iff hy).mp ha
  obtain ⟨_,bm,_,gm,gr⟩ := (first_iff hy).mp hb
  have cp : pair p (pair b g) ∈ C₀ := pair_mem_prod.mpr ⟨hp,hb⟩
  have le : pair (pair b g) (pair a f) ∈ (Q₀).orderCode :=
    rel_pair.mpr ⟨hb,ha,(cmp_iff bm gm am fm).mpr ind⟩
  refine ⟨⟨_,cp⟩,?_,_,_,_,rfl,(pair_mem_prod.mp (gr.1 gg)).1⟩
  unfold InternalForcing.le
  rw [ev]
  exact (together_le W P Q₀ hp hb hp ha).mpr ⟨P.refl ⟨p,hp⟩,le⟩

theorem finite_settle (v : (A₀).Conditions) (x K : ZFSet.{u})
    (fin : Set.Finite {a : ZFSet.{u} | a ∈ g}) :
    ∃ u : (A₀).Conditions, (A₀).le u v ∧
      Settled M C₀ O₀ (request M t C₀ K) t ∅ x g u.val := by
  suffices work : ∀ S : Set ZFSet.{u}, S.Finite →
      ∃ u : (A₀).Conditions, (A₀).le u v ∧ ∃ p a f, u.val = pair p (pair a f) ∧
      ∀ y ∈ insert t t, ∀ w ∈ t, pair ∅ (pair y w) ∈ S →
        w ∈ a ∧ Decided C₀ O₀ (request M t C₀ K) (pair x y) u.val by
    obtain ⟨u,le,p,a,f,e,ok⟩ := work _ fin
    refine ⟨u,le,?_⟩
    have m := u.property
    rw [e] at m ok ⊢
    exact (settled_iff W P hn ht hy m).mpr ⟨fun y hy w hw h => (ok y hy w hw h).1,
      fun y hy w hw h => (ok y (mem_insert_of_mem _ hy) w hw h).2⟩
  intro S hs
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨p,_,a,f,_,e⟩ := decompose W P hn ht hy v.property
    exact ⟨v,(A₀).refl v,p,a,f,e,fun _ _ _ _ m => m.elim⟩
  | @insert k S _ _ ih =>
    obtain ⟨u,l,p,a,f,e,ok⟩ := ih
    by_cases mark : ∃ y ∈ insert t t, ∃ w ∈ t, k = pair ∅ (pair y w)
    · obtain ⟨y,_,w,hw,rfl⟩ := mark
      obtain ⟨s,su,b,c,d,es,old⟩ := add_target W P hn ht hy hd dn hi reg u hw
      obtain ⟨r,rs,dec⟩ := decide_one A₀ s (request M t C₀ K) (pair x y)
      obtain ⟨m,_,b',f',_,er⟩ := decompose W P hn ht hy r.property
      have ru := (A₀).trans rs su
      have rm := r.property
      have um := u.property
      have sm := s.property
      have ru' := ru
      unfold InternalForcing.le at rs ru'
      rw [er] at rm
      rw [es] at sm
      rw [e] at um
      rw [er,es] at rs
      rw [er,e] at ru'
      refine ⟨r,(A₀).trans ru l,m,b',f',er,?_⟩
      intro i hi j hj entry
      rcases Set.mem_insert_iff.mp entry with k|k
      · obtain ⟨rfl,rfl⟩ := pair_inj.mp (pair_inj.mp k).2
        exact ⟨(restrict_graph W P hn ht hy rm sm rs).1 old,dec⟩
      obtain ⟨vertex,bit⟩ := ok i hi j hj k
      exact ⟨(restrict_graph W P hn ht hy rm um ru').1 vertex,decided_mono ru bit⟩
    · refine ⟨u,l,p,a,f,e,?_⟩
      intro i hi j hj entry
      exact ok i hi j hj ((Set.mem_insert_iff.mp entry).resolve_left
        (fun eq => mark ⟨i,hi,j,hj,eq.symm⟩))

end MixedBV.Ground.Relative.Native.Signed
end
