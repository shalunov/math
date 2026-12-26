import IU222Flip
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

/- A cylinder of length n fixes n distinct (row,bit) sites. Its cost
   is 2^(-n). A budget certificate places a disjoint binary prefix of
   that length under the common k-zero prefix, costing at most 2^(-k).
   All arrays of sites, bits, lengths and payment strings live in M.
   This definition does not appeal to a measure on external points. -/
def Sites (M : Model.{u}) (I U T : M.obj) (j n : N M) :=
  (∀ t, t < n → M.mem (read M U (cp j t).v) I) ∧
  ∀ t u, t < n → u < n → read M U (cp j t).v = read M U (cp j u).v →
    val M T (cp j t) = val M T (cp j u) → t = u

def Hit (M : Model.{u}) (U T X r : M.obj) (j n : N M) :=
  ∀ t, t < n →
    bit (row M r (read M U (cp j t).v)) (val M T (cp j t)) = bit (row M X j.v) t

def Budget (M : Model.{u}) (A L W : M.obj) (k : N M) :=
  (∀ j : N M, M.mem j.v A → k ≤ val M L j ∧
    ∀ t, t < k → ¬ M.mem t.v (read M W j.v)) ∧
  ∀ j l : N M, M.mem j.v A → M.mem l.v A → j < l →
    ∃ t, t < val M L j ∧ t < val M L l ∧
      ¬ (M.mem t.v (read M W j.v) ↔ M.mem t.v (read M W l.v))

def Cover (M : Model.{u}) (I : M.obj) (E : M.obj → Prop) (k : N M) :=
  ∃ A L W U T X, Budget M A L W k ∧
    (∀ j : N M, M.mem j.v A → Sites M I U T j (val M L j)) ∧
    ∀ r, Rows M I r → E r →
      ∃ j : N M, M.mem j.v A ∧ Hit M U T X r j (val M L j)

def Null (M : Model.{u}) (I : M.obj) (E : M.obj → Prop) :=
  ∀ k : N M, Cover M I E k

def Typical (M : Model.{u}) (I : M.obj) (E : M.obj → Prop) :=
  Null M I (fun r => ¬ E r)

def Positive (M : Model.{u}) (I : M.obj) (E : M.obj → Prop) :=
  ¬ Null M I E

variable {I J : M.obj} {E P : M.obj → Prop}

theorem Null.subset (h : Null M I E) (u : ∀ r, Rows M I r → P r → E r) : Null M I P := by
  intro k
  obtain ⟨a,l,w,v,t,x,b,s,g⟩ := h k
  exact ⟨a,l,w,v,t,x,b,s,fun r hr p => g _ hr (u r hr p)⟩

theorem Typical.imp (h : Typical M I E) (u : ∀ r, Rows M I r → E r → P r) :
    Typical M I P :=
  Null.subset h (fun r hr p e => p (u r hr e))

theorem typical_all (u : ∀ r, Rows M I r → E r) : Typical M I E :=
  fun _ => ⟨M.empty,M.empty,M.empty,M.empty,M.empty,M.empty,
    ⟨fun _ h => (M.empty_spec _ h).elim,fun _ _ h => (M.empty_spec _ h).elim⟩,
    fun _ h => (M.empty_spec _ h).elim,fun r hr p => (p (u r hr)).elim⟩

theorem empty_law (M : Model.{u}) (E : M.obj → Prop) :
    Typical M M.empty E ↔ E M.empty := by
  constructor
  · intro h
    have z : Rows M M.empty M.empty :=
      fun x => ⟨fun hx => (M.empty_spec _ hx).elim,fun ⟨_,hu,_⟩ => (M.empty_spec _ hu).elim⟩
    apply byContradiction
    intro hn
    obtain ⟨a,l,w,v,t,x,b,s,g⟩ := h 1
    obtain ⟨j,hj,_⟩ := g _ z hn
    exact M.empty_spec _ ((s _ hj).1 0 (Sle.mp (b.1 j hj).1))
  · intro h
    apply typical_all
    intro r hr
    have e := M.ext r M.empty (fun x => ⟨fun u => by
      obtain ⟨_,q,_⟩ := (hr _).mp u
      exact (M.empty_spec _ q).elim,fun u => (M.empty_spec _ u).elim⟩)
    exact e.symm ▸ h

theorem pull_null (u : M.sub J I) (h : Null M J E) :
    Null M I (fun r => E (restrict M J r)) := by
  intro k
  obtain ⟨a,l,w,v,t,x,b,s,g⟩ := h k
  refine ⟨a,l,w,v,t,x,b,fun j hj => ⟨fun i hi => u _ ((s j hj).1 i hi),(s j hj).2⟩,?_⟩
  intro r _ he
  obtain ⟨j,hj,d⟩ := g _ (restricted _ _ _) he
  refine ⟨j,hj,fun i hi => ?_⟩
  have z := d i hi
  rwa [restrict_at ((s j hj).1 i hi)] at z

/-- Reserve the prefixes 0^(k+j)1. Their lengths are k+j+1. -/
theorem unary_budget (k : N M) :
    ∃ L W, Budget M M.omega L W k ∧ ∀ j, val M L j = S (plus k j) := by
  obtain ⟨l,hl⟩ := seq_exists M (f:=fun i => (S (plus k i)).v) (by fu)
  obtain ⟨w,hw⟩ := seq_exists M (f:=fun i => M.pair (plus k i).v (plus k i).v) (by fu)
  have e (j) : val M l j = S (plus k j) := by rw [val,hl,asN_v]
  have bitw (t j : N M) : M.mem t.v (read M w j.v) ↔ t = plus k j := by
    rw [hw,M.pair_spec,or_self]; exact ⟨N.ext,congrArg _⟩
  refine ⟨l,w,⟨?_,?_⟩,e⟩
  · intro j _
    rw [e]
    refine ⟨le_of_lt (ltS.mpr (leP _ _)),fun t ht ht' => ?_⟩
    rw [(bitw t j).mp ht'] at ht
    exact ir k (llt (leP _ _) ht)
  · intro i j _ _ h
    rw [e,e]
    refine ⟨plus k i,next _,trans (strictR k h) (next _),fun u => ?_⟩
    have z := (bitw _ _).mp (u.mp ((bitw _ _).mpr rfl))
    exact ir _ (show i < i from (cancel z).symm ▸ h)

theorem listed_row_null {i : M.obj} (hi : M.mem i I) (g : M.obj) :
    Null M I (fun r => ∃ j : N M, row M r i = row M g j.v) := by
  intro k
  obtain ⟨l,w,b,_⟩ := unary_budget k
  obtain ⟨u,hu⟩ := seq_exists M (f:=fun _ => i) (by fo)
  obtain ⟨t,ht⟩ := seq_exists M (f:=fun v => (IU823FO.hi v).v) (by fu)
  have e (j v : N M) : val M t (cp j v) = v := by rw [val,ht,hi_cp,asN_v]
  refine ⟨M.omega,l,w,u,t,g,b,fun j _ => ⟨?_,?_⟩,?_⟩
  · intro v _
    rw [hu]; exact hi
  · intro v q _ _ _ a
    rwa [e,e] at a
  · rintro r _ ⟨j,hj⟩
    exact ⟨j,j.ok,fun v _ => by rw [hu,e,hj]⟩

theorem frozen_diffuse {i B : M.obj} (hi : M.mem i I) (a : Real M)
    (fin : FiniteIn M B) (d : DegreeSet M B) :
    Null M I (fun r => Below M B (join a (row M r i))) := by
  obtain ⟨g,s,h⟩ := joined_lower_roster fin d a
  apply (listed_row_null hi g).subset
  intro r _ hr
  obtain ⟨j,hj⟩ := (h _).mp hr
  exact ⟨j,by rw [show row M g j.v = _ from congrArg (view M) (seq_read s j hj),view_eq]⟩

end IU222FO
