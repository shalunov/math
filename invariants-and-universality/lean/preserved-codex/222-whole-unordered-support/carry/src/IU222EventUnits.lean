import IU222JointCells
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {k n b : N M}

/-- Stage witness demanded of every actual open envelope at scale k.
No identification of an internal natural with a standard number. -/
def Earn (P : Real M → Prop) (k b : N M) :=
  ∀ U, Envelop P U → ∃ m, Reaches U 0 k b m

def units (P : Real M → Prop) (k : N M) :=
  minim (fun b => ¬Earn P k (S b))

theorem earnD {P : Γ → Real M → Prop} {k b : Γ → N M} (a : Num A k) (v : Num A b)
    (d : D A.up.up (fun t => P t.1.1 (view M t.2))) :
    D A (fun t => Earn (P t) (k t) (b t)) := by
  apply allR
  let U := RV.view (V.last A)
  apply D.imp (allR (d.imp (openD U.up (Num.const _) (RV.view (V.last _)))))
  apply D.exN
  exact reachesD U.up (Num.const _) a.up.up v.up.up (Num.norm (V.last _))

theorem unitsD {P : Γ → Real M → Prop} {k : Γ → N M} (a : Num A k)
    (d : D A.up.up.up (fun t => P t.1.1.1 (view M t.2))) :
    Num A (fun t => units (P t) (k t)) :=
  minD (P:=fun t b => ¬Earn (P t) (k t) (S b))
    (earnD (A:=A.up) (P:=fun t => P t.1) a.up (Num.norm (V.last _)).s d).neg

theorem earn_le (a : Earn P k b) : b ≤ pow k := by
  obtain ⟨U,h⟩ := all_open M
  obtain ⟨_,l⟩ := a U (fun _ _ => h _)
  exact reaches_le l

theorem earn_zero (P : Real M → Prop) (k : N M) : Earn P k 0 :=
  fun _ _ => ⟨0,by unfold Reaches; rw [zero_stretch]; exact zle _⟩

theorem unit_spec (p : Region M P) (k : N M) : Earn P k (units P k) ∧
    ∃ U, Envelop P U ∧ IU821FO.Below U k (S (units P k)) := by
  have h : Smallest (fun b => ¬Earn P k (S b)) (units P k) :=
    min_spec (fun i => (earnD (P:=fun _ => P) (Num.const _) i.s
      (p (RV.view (V.last _)))).neg)
      ⟨pow k,fun a => nlt (earn_le a) (next _)⟩
  constructor
  · generalize units P k = i at h ⊢
    rcases casesN i with rfl|⟨j,rfl⟩
    · exact earn_zero _ _
    exact not_not.mp (h.2 j (next _))
  obtain ⟨U,u⟩ := not_forall.mp h.1
  exact ⟨U,not_not.mp (fun t => u (fun z => (t z).elim)),fun v => u (fun _ => v)⟩

theorem earn_iff (p : Region M P) (k b : N M) : Earn P k b ↔ b ≤ units P k := by
  obtain ⟨h,U,u,m⟩ := unit_spec p k
  constructor
  · intro v
    obtain ⟨j,s⟩ := v _ u
    exact (total _ _).resolve_right (fun l => m ⟨j,ll (stretch_mono _ (Sle.mpr l)) s⟩)
  intro l V t
  obtain ⟨j,z⟩ := h V t
  exact ⟨j,ll (stretch_mono _ l) z⟩

theorem units_mono (p : Region M P) (q : Region M Q) (v : ∀ r, P r → Q r) (k : N M) :
    units P k ≤ units Q k := (earn_iff q _ _).mp
  (fun _ u => (unit_spec p _).1 _ (fun r t => u r (v r t)))

theorem units_range (p : Region M P) (k : N M) : units P k ≤ pow k :=
  earn_le (unit_spec p k).1

/-- The whole interval represented at scale k encloses every finer
reading of the same event, on both sides. -/
theorem units_refine (p : Region M P) (k l : N M) :
    stretch (units P k) l ≤ units P (plus k l) ∧
    units P (plus k l) < stretch (S (units P k)) l := by
  obtain ⟨u,U,a,b⟩ := unit_spec p k
  constructor
  · apply (earn_iff p _ _).mp
    intro V v
    obtain ⟨m,h⟩ := u _ v
    refine ⟨m,?_⟩
    rw [Reaches,stretch_swap,stretch_assoc]
    exact stretch_mono _ h
  obtain ⟨m,h⟩ := (unit_spec p (plus k l)).1 U a
  apply (split_lt _ _).resolve_right
  intro e
  apply b
  refine ⟨m,?_⟩
  have t := ll (stretch_mono _ e) h
  rw [stretch_swap,stretch_assoc] at t
  exact cancel_stretch t

theorem thin_units (p : Region M P) (a : Thin P k) : units P k ≤ 1 := by
  obtain ⟨U,u,v⟩ := a
  obtain ⟨V,e⟩ := mark_set (fun _ w => Mark U k w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  have w : Envelop P V := by
    intro r h
    obtain ⟨y,z,t⟩ := v _ h
    exact ⟨y,(e _ _).mpr z,t⟩
  obtain ⟨m,b⟩ := (unit_spec p k).1 V w
  have y : charge V 0 m = charge U k m := by
    have r : IU821FO.Hit V 0 m = IU821FO.Hit U k m := by
      funext i; simp only [IU821FO.Hit,e]
    rw [charge,r]; rfl
  unfold Reaches at b
  rw [y] at b
  exact cancel_stretch (ll b ((bound_iff _ _).mp u _))

theorem zero_thin (p : Region M P) (a : units P k = 0) : Thin P k := by
  obtain ⟨_,U,u,t⟩ := unit_spec p k
  obtain ⟨V,e⟩ := mark_set (fun _ w => Mark U 0 w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨V,(bound_iff _ _).mpr ?_,fun r h => ?_⟩
  · intro m
    have y : IU821FO.Hit V k m = IU821FO.Hit U 0 m := by
      funext i; simp only [IU821FO.Hit,e]
    rw [charge,y]
    rw [a] at t
    exact .inr ((split_lt _ _).resolve_right (fun v => t ⟨m,v⟩))
  obtain ⟨y,z,b⟩ := u _ h
  exact ⟨y,(e _ _).mpr z,b⟩

theorem units_null (p : Region M P) : Vanishes P ↔ ∀ k, units P k = 0 := by
  refine ⟨fun h k => anti ?_ (zle _),fun h k => zero_thin p (h k)⟩
  have l := ll (units_refine p k 1).1 (thin_units p (h _))
  rcases casesN (units P k) with e|⟨j,e⟩
  · exact .inl e
  rw [e,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,sp] at l
  exact (nlt (ltS.mp (Sle.mp l)) (llt (zle j) (by rw [ps]; exact ltS.mpr (leP _ _)))).elim

end IU222FO.Decode
