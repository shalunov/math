import IU222Index
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

/-- A finite set is the range of an internally finite sequence, possibly empty. -/
def FiniteIn (M : Model.{u}) (D : M.obj) :=
  ∃ (n : N M) (e : M.obj), ∀ z, M.mem z D ↔ ∃ j, j < n ∧ read M e j.v = z

def DegreeSet (M : Model.{u}) (D : M.obj) :=
  ∀ z, M.mem z D → ∃ r : Real M, degree r = z

/-- A partial enumeration with no extraneous pairs. Undefined entries are padding. -/
def Sequence (M : Model.{u}) (g : M.obj) :=
  (∀ z, M.mem z g → ∃ (j : N M) (r : Real M), z = M.ordered j.v r.v) ∧
  ∀ (j : N M) y z, M.atPair g j.v y → M.atPair g j.v z → y = z

def Lists (M : Model.{u}) (g : M.obj) (p : Real M → Prop) :=
  Sequence M g ∧ ∀ r : Real M, p r ↔ ∃ j : N M, M.atPair g j.v r.v

theorem seq_read {g : M.obj} (s : Sequence M g) (i : N M) {x}
    (h : M.atPair g i.v x) : read M g i.v = x :=
  pick_spec h (fun _ k => s.2 i _ _ k h)

theorem list_of_relation (R : N M → Real M → Prop)
    (d : D (base M).up (fun a => R (asN M a.1) (view M a.2)))
    (u : ∀ i x y, R i x → R i y → x = y) :
    ∃ g, Lists M g (fun x => ∃ i, R i x) := by
  obtain ⟨a,h⟩ := sep M.omega (p:=fun t => ∃ x : Real M, R (asN M t) x) (D.exR d)
  let v := fun t => pick M.empty (fun z => z = (view M z).v ∧ R (asN M t) (view M z))
  have dv : V (base M) v := by
    apply V.pick (r:=fun t z => z = (view M z).v ∧ R (asN M t) (view M z)) (V.const _)
    exact D.and (by fr) d
  have e (t) (x : Real M) (hx : R (asN M t) x) : v t = x.v := by
    apply pick_spec (p:=fun z => z = (view M z).v ∧ R (asN M t) (view M z))
    · rw [view_eq]; exact ⟨rfl,hx⟩
    · exact fun z hz => hz.1.trans (congrArg Real.v (u _ _ _ hz.2 hx))
  obtain ⟨g,hg⟩ := replace a ((V.root _).ord dv)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (hg z).mp hz
    obtain ⟨w,x,hx⟩ := (h t).mp ht
    exact ⟨⟨_,w⟩,x,congrArg (M.ordered t) (e t x hx)⟩
  · intro i y z hy hz
    obtain ⟨_,_,r⟩ := (hg _).mp hy
    obtain ⟨_,_,s⟩ := (hg _).mp hz
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) r
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) s
    rfl
  · intro x
    constructor
    · rintro ⟨i,hi⟩
      have hh : R (asN M i.v) x := by rwa [asN_v]
      exact ⟨i,(hg _).mpr ⟨_,(h _).mpr ⟨i.ok,x,hh⟩,congrArg (M.ordered i.v) (e _ _ hh).symm⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨t,ht,r⟩ := (hg _).mp hi
      obtain ⟨_,y,hy⟩ := (h t).mp ht
      have he := Real.ext (s:=y) (r:=x) ((op_inj (M:=M) r).2.trans (e _ _ hy))
      exact ⟨asN M t,he.symm ▸ hy⟩

/-- Finite choice is performed by internal induction for each individual
    output. There is no selection of representatives across the input space. -/
theorem representatives {B : M.obj} (fin : FiniteIn M B) (d : DegreeSet M B) :
    ∃ (n : N M) (e : M.obj), ∀ z, M.mem z B ↔
      ∃ i, i < n ∧ degree (view M (read M e i.v)) = z := by
  obtain ⟨n,t,h⟩ := fin
  let P := fun m : N M => m ≤ n → ∃ e, ∀ i, i < m →
    degree (view M (read M e i.v)) = read M t i.v
  have baseP : P 0 := fun _ => ⟨M.empty,fun i u => (lt0 i u).elim⟩
  have step (m) (ih : P m) : P (S m) := by
    intro hm
    obtain ⟨e,k⟩ := ih (le_of_lt (Sle.mp hm))
    obtain ⟨r,hr⟩ := d _ ((h _).mpr ⟨m,Sle.mp hm,rfl⟩)
    obtain ⟨f,hf⟩ := seq_exists M (f:=fun i => if i=m then r.v else read M e i.v)
      (by apply V.ite <;> fo)
    refine ⟨f,fun i hi => ?_⟩
    rw [hf]
    rcases ltS.mp hi with rfl|u
    · rw [ite_eq_left rfl,view_eq,hr]
    · rw [ite_eq_right (show i ≠ m from fun q => ir i (q.symm ▸ u))]
      exact k i u
  have ded : D (base M) (fun z => P (asN M z)) := by
    unfold P
    repeat' first | with_reducible apply V.degree | fo5
  obtain ⟨e,he⟩ := D.ind (r:=P) ded baseP step n (IU823FO.refl _)
  refine ⟨n,e,fun z => (h z).trans ?_⟩
  exact ⟨fun ⟨i,u,v⟩ => ⟨i,u,(he _ u).trans v⟩,fun ⟨i,u,v⟩ => ⟨i,u,(he _ u).symm.trans v⟩⟩

def Below (M : Model.{u}) (B : M.obj) (x : Real M) :=
  ∃ y : Real M, M.mem (degree y) B ∧ TLe x y

theorem class_union {B : M.obj} (d : DegreeSet M B) (z : M.obj) :
    M.mem z (M.sUnion B) ↔ ∃ x : Real M, z = x.v ∧ M.mem (degree x) B := by
  rw [M.union_spec]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨y,rfl⟩ := d b hb
    obtain ⟨x,rfl,u,v⟩ := (degree_spec y _).mp h
    exact ⟨x,rfl,((degree_eq y x).mpr ⟨u,v⟩) ▸ hb⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨_,hx,(degree_spec x _).mpr ⟨_,rfl,TLe.refl _,TLe.refl _⟩⟩

theorem subset_list {B : M.obj} (fin : FiniteIn M B) (d : DegreeSet M B)
    (p : Real M → Prop) (dp : D (base M) (fun a => p (view M a)))
    (sub : ∀ x, p x → Below M B x) : ∃ g, Lists M g p := by
  obtain ⟨n,e,k⟩ := representatives fin d
  let R := fun (j : N M) (x : Real M) => p x ∧ lo j < n ∧
    Evaluated (view M (read M e (lo j).v)) x (hi j)
  have defR : D (base M).up (fun a => R (asN M a.1) (view M a.2)) := by
    apply D.and
    · apply D.pull (B:=(base M).up) (r:=fun a => a.2) dp
      intro t ht
      rcases ht with rfl|⟨b,rfl⟩
      · exact .inl rfl
      · exact Ctx.param _ _
    · repeat' first | with_reducible apply definable_evaluated | fo5
  have hh (x) : (∃ i, R i x) ↔ p x := by
    constructor
    · rintro ⟨_,h,_⟩; exact h
    · intro h
      obtain ⟨y,hy,l⟩ := sub x h
      obtain ⟨i,hi,u⟩ := (k _).mp hy
      obtain ⟨b,hb⟩ := (indexed_iff _ _).mpr (l.trans ((degree_eq _ _).mp u).2)
      exact ⟨cp i b,by simp only [R,lo_cp,hi_cp]; exact ⟨h,hi,hb⟩⟩
  obtain ⟨g,hg,t⟩ := list_of_relation R defR (fun _ _ _ a b => indexed_unique a.2.2 b.2.2)
  exact ⟨g,hg,fun x => (hh x).symm.trans (t x)⟩

theorem entire_roster {B : M.obj} (fin : FiniteIn M B) (d : DegreeSet M B) :
    ∃ g, Sequence M g ∧ ∀ z, M.mem z (M.sUnion B) ↔ ∃ j : N M, M.atPair g j.v z := by
  obtain ⟨g,s,h⟩ := subset_list fin d (fun x => M.mem (degree x) B)
    (by apply V.mem; exact V.degree (RV.view (V.root M)); exact V.const _)
    (fun x hx => ⟨x,hx,TLe.refl x⟩)
  refine ⟨g,s,fun z => (class_union d z).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact (h x).mp hx
  · rintro ⟨j,hj⟩
    obtain ⟨i,r,e⟩ := s.1 _ hj
    obtain ⟨_,rfl⟩ := op_inj (M:=M) e
    exact ⟨_,rfl,(h r).mpr ⟨j,hj⟩⟩

theorem lower_roster {B : M.obj} (fin : FiniteIn M B) (d : DegreeSet M B) :
    ∃ g, Lists M g (Below M B) :=
  subset_list fin d _ (by unfold Below; repeat' first | with_reducible apply V.degree | fo5)
    (fun _ h => h)

theorem joined_lower_roster {B : M.obj} (fin : FiniteIn M B) (d : DegreeSet M B)
    (a : Real M) : ∃ g, Lists M g (fun x => Below M B (join a x)) :=
  subset_list fin d _ (by unfold Below
                          repeat' first | with_reducible apply V.degree |
                            with_reducible apply RV.join | fo5)
    (by rintro x ⟨y,u,v⟩; exact ⟨y,u,(join_r a x).trans v⟩)

end IU222FO
