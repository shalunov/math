import Greedy224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {y w v i B : M.obj} {n m : N M}

def Passes (M : Model.{u}) (I K b y : M.obj) :=
  ∀ F, Head M I F → ∀ i, M.mem i F → Extend M I K b F i (IU224.restrict M F y)

theorem run_step (q : Numbered M I e) (g : Passes M I K b y)
    (seed : ∀ i, M.mem i I → degree (IU821FO.entry M B (serial M e i)) = read M y i)
    (hw : IU222FO.Rows M (front M I e n) w) (r : Run M I e K b y B n w)
    (hi : M.mem i I) (s : serial M e i = n) :
    ∃ v, IU222FO.Rows M (front M I e (S n)) v ∧ Run M I e K b y B (S n) v := by
  let E := front M I e n
  let F := front M I e (S n)
  have a : M.mem i F := (front_mem _).mpr ⟨hi,by rw [s]; exact next _⟩
  have ne : ¬ M.mem i E := fun z => (ne_of_lt ((front_mem _).mp z).2) s
  have sub : M.sub E F := fun j hj => (erase_spec M F i j).mp
    (by rw [front_erase q hi s]; exact hj) |>.1
  have ok : ∃ k, Enabled M I e K b y B i w k := by
    have p := g F (front_head q _) i a
    unfold Extend at p
    dsimp only at p
    rw [front_erase q hi s] at p
    have d : draw M E b w = IU224.restrict M E (IU224.restrict M F y) := by
      apply array_eq (drawn _ _ _ _) (f:=fun j => degree (X M b w j))
        (p:=read M (IU224.restrict M F y)) (array_spec (by fo))
      intro j hj
      rw [IU224.restrict,IU224.lookup ((V.const y).rd (V.root _)) (sub j hj)]
      exact (r.2 j hj).1
    obtain ⟨z,u,l⟩ := p w hw d r.1
    rw [IU224.restrict,IU224.lookup ((V.const y).rd (V.root _)) a] at l
    have t := ((degree_eq _ _).mp (l.trans (seed i hi).symm)).1
    obtain ⟨k,hk⟩ := (indexed_iff _ _).mpr ((join_r _ _).trans t)
    refine ⟨k,z,?_,l,hk⟩
    rw [s]; exact u
  obtain ⟨k,hk⟩ := least (enabledD I e K b y B i w) ok
  obtain ⟨z,u,t,h⟩ := hk.1
  rw [s] at u
  let v := splice M F E w z
  have kept (j) (hj : M.mem j E) : IU222FO.row M v j = IU222FO.row M w j := by
    unfold v; rw [splice_at (sub j hj),ite_eq_left hj]
  refine ⟨v,spliced _ _ _ _ _,u,fun j hj => ?_⟩
  have prev (x) (hx : M.mem x (front M I e (serial M e j))) :
      IU222FO.row M v x = IU222FO.row M w x := by
    obtain ⟨p,l⟩ := (front_mem _).mp hx
    exact kept x ((front_mem _).mpr ⟨p,tll l (ltS.mp ((front_mem _).mp hj).2)⟩)
  unfold Greedy
  rw [enabled_eq K b y B prev]
  by_cases eq : j = i
  · subst j
    have get : IU222FO.row M v i = IU222FO.row M z i := by
      unfold v; rw [splice_at a,ite_eq_right ne]
    rw [X,get]
    exact ⟨t,k,hk,h⟩
  have p : M.mem j E := by
    unfold E; rw [← front_erase q hi s]; exact (erase_spec _ _ _ _).mpr ⟨hj,eq⟩
  rw [X,kept _ p]
  exact r.2 _ p

theorem finite_run (q : Numbered M I e) (g : Passes M I K b y)
    (seed : ∀ i, M.mem i I → degree (IU821FO.entry M B (serial M e i)) = read M y i)
    (start : Good M I K M.empty M.empty) (n : N M) :
    ∃ w, IU222FO.Rows M (front M I e n) w ∧ Run M I e K b y B n w := by
  apply D.ind (r:=fun t => ∃ w, IU222FO.Rows M (front M I e t) w ∧ Run M I e K b y B t w) _ _ _ n
  · apply D.ex
    exact (d_rows (frontD (Num.norm (V.root _)).up) (V.last _)).and
      (runD (Num.norm (V.root _)).up (V.last _))
  · have empty : front M I e 0 = M.empty := by
      apply M.ext
      intro j
      rw [front_mem]
      exact iff_of_false (fun h => lt0 _ h.2) (M.empty_spec _)
    refine ⟨M.empty,?_,by rw [empty]; exact start,fun j hj => ?_⟩
    · rw [empty]
      exact fun z => iff_of_false (M.empty_spec _) (fun ⟨_,u,_⟩ => M.empty_spec _ u)
    exact (lt0 _ ((front_mem _).mp hj).2).elim
  rintro t ⟨w,hw,r⟩
  by_cases p : ∃ i, M.mem i I ∧ serial M e i = t
  · obtain ⟨i,hi,s⟩ := p
    exact run_step q g seed hw r hi s
  have eq : front M I e (S t) = front M I e t := by
    apply M.ext
    intro i
    rw [front_mem,front_mem,ltS]
    exact and_congr_right fun hi =>
      ⟨fun l => l.resolve_left (fun s => p ⟨i,hi,s⟩),le_of_lt⟩
  unfold Run
  rw [eq]
  exact ⟨w,hw,r⟩

end Joined224
