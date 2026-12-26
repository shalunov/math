import IU863Sem
import IU823Interpret
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

/-- Exact graph on the quotient, with no spurious pairs. -/
def QuotGraph (f : Real M → M.obj) (g : M.obj) : Prop :=
  (∀ z, M.mem z g ↔ ∃ r, z = M.ordered (degree r) (f r)) ∧
    ∀ d y z, M.atPair g d y → M.atPair g d z → y = z

theorem graph_field {f : Real M → M.obj}
    (d : V (base M) (fun a => f (view M a))) : Field f := by
  obtain ⟨G,h⟩ := replace (M.power M.omega) ((V.root M).ord d)
  refine ⟨G,fun z => (h z).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp ha⟩
    exact ⟨r,congrArg (fun y => M.ordered a (f y)) (view_eq r)⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩

theorem dmap_iff (f : Real M → M.obj) :
    DMap f ↔ ∃ g, QuotGraph f g := by
  constructor
  · rintro ⟨hf,inv⟩
    obtain ⟨F,_,rfl⟩ := (field_iff _).mp hf
    have d := RV.view (V.root M)
    obtain ⟨g,hg⟩ := replace (M.power M.omega)
      ((V.degree d).ord ((V.const F).rd d.v))
    have desc (z) : M.mem z g ↔ ∃ r, z = M.ordered (degree r) (AtField M F r) := by
      refine (hg z).trans ⟨?_,?_⟩
      · rintro ⟨a,_,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨r,rfl⟩
        exact ⟨_,(M.power_spec _ _).mpr r.sub,by rw [view_eq]; rfl⟩
    refine ⟨g,desc,fun d y z hy hz => ?_⟩
    obtain ⟨r,h⟩ := (desc _).mp hy
    obtain ⟨s,k⟩ := (desc _).mp hz
    obtain ⟨a,u⟩ := op_inj (M:=M) h
    obtain ⟨b,v⟩ := op_inj (M:=M) k
    exact u.trans ((inv r s (a.symm.trans b)).trans v.symm)
  · rintro ⟨g,h,uniq⟩
    have ev (x) : M.atPair g (degree x) (f x) := (h _).mpr ⟨x,rfl⟩
    refine ⟨?_,fun x y e => uniq _ _ _ (ev x) (e.symm ▸ ev y)⟩
    have eq : f = fun x => read M g (degree x) := by
      funext x
      exact (pick_spec (p:=M.atPair g (degree x)) (ev x)
        (fun _ hz => uniq _ _ _ hz (ev x))).symm
    rw [eq]
    exact graph_field ((V.const _).rd (V.degree (RV.view (V.root M))))

/-- An arbitrary internal function with domain D has a real-indexed field.
    No section of the quotient map is used. -/
theorem from_quotient (D g : M.obj) (hd : ∀ d, M.mem d D ↔ ∃ r, d = degree (M:=M) r)
    (valid : ∀ z, M.mem z g → ∃ d y, M.mem d D ∧ z = M.ordered d y)
    (totality : ∀ d, M.mem d D → ∃ y, M.atPair g d y ∧ ∀ z, M.atPair g d z → z = y) :
    ∃ f, DMap (M:=M) f ∧ QuotGraph f g := by
  let f (r : Real M) := read M g (degree r)
  have e (d) (h : M.mem d D) : M.atPair g d (read M g d) ∧
      ∀ z, M.atPair g d z → z = read M g d := by
    obtain ⟨y,p,u⟩ := totality d h
    unfold IU823FO.read; rw [pick_spec p u]; exact ⟨p,u⟩
  have q : QuotGraph f g := by
    constructor
    · intro z
      constructor
      · intro hz
        obtain ⟨d,y,k,rfl⟩ := valid z hz
        obtain ⟨x,rfl⟩ := (hd _).mp k
        exact ⟨x,congrArg (M.ordered _) ((e _ k).2 _ hz)⟩
      · rintro ⟨r,rfl⟩
        exact (e _ ((hd _).mpr ⟨r,rfl⟩)).1
    · intro d y z hy hz
      obtain ⟨a,b,ha,t⟩ := valid _ hy
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) t
      exact ((e d ha).2 _ hy).trans ((e d ha).2 _ hz).symm
  exact ⟨f,(dmap_iff _).mpr ⟨_,q⟩,q⟩

/-- The model has a surjection from an ordinal below its own omega.
    Empty domain is allowed. -/
def Enumerates (M : Model.{u}) (n : N M) (a G : M.obj) : Prop :=
  (∀ z, M.mem z G → ∃ (i : N M) (y : M.obj), i < n ∧ M.mem y a ∧ z = M.ordered i.v y) ∧
  (∀ i, i < n → ∃ y, M.atPair G i.v y ∧ ∀ z, M.atPair G i.v z → z = y) ∧
  ∀ y, M.mem y a → ∃ i : N M, i < n ∧ M.atPair G i.v y

theorem finite_empty : FiniteSet (M:=M) M.empty :=
  ⟨0,M.empty,fun _ h => (M.empty_spec _ h).elim⟩

theorem finite_iff (a : M.obj) :
    FiniteSet (M:=M) a ↔ ∃ (n : N M) (G : M.obj), Enumerates M n a G := by
  constructor
  · rintro ⟨n,h,hu⟩
    by_cases existsY : ∃ y, M.mem y a
    · obtain ⟨y0,hy0⟩ := existsY
      let t := fun x => if M.mem (read M h x) a then read M h x else y0
      have d : V (base M) t := by unfold t; apply V.ite <;> fo
      obtain ⟨G,hG⟩ := replace n.v ((V.root M).ord d)
      have idx (x) (hx : M.mem x n.v) : M.mem x M.omega := by
        have hs : M.sub n.v M.omega := by
          apply D.ind (r:=fun k => M.sub k.v M.omega) _ _ _ n
          · unfold Sets.sub; fo
          · exact fun z h0 => (M.empty_spec z h0).elim
          · intro k ih z hz
            change M.mem z (M.sUnion (M.pair k.v (M.pair k.v k.v))) at hz
            obtain ⟨a',ha',u⟩ := (M.union_spec _ _).mp hz
            rcases (M.pair_spec _ _ _).mp ha' with rfl|rfl
            · exact ih _ u
            · rcases (M.pair_spec _ _ _).mp u with rfl|rfl <;> exact k.ok
        exact hs x hx
      refine ⟨n,G,?_,?_,?_⟩
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := (hG _).mp hz
        refine ⟨⟨x,idx x hx⟩,_,hx,?_,rfl⟩
        unfold t; split <;> assumption
      · intro i hi
        refine ⟨t i.v,(hG _).mpr ⟨_,hi,rfl⟩,fun z hz => ?_⟩
        obtain ⟨x,_,he⟩ := (hG _).mp hz
        obtain ⟨rfl,u⟩ := op_inj (M:=M) he
        exact u
      · intro y hy
        obtain ⟨i,hi,w,uniq⟩ := hu y hy
        refine ⟨i,hi,(hG _).mpr ⟨_,hi,?_⟩⟩
        unfold t IU823FO.read; rw [pick_spec w uniq,ite_eq_left hy]
    · exact ⟨0,M.empty,fun z hz => (M.empty_spec z hz).elim,
        fun i hi => (lt0 i hi).elim,fun y hy => (existsY ⟨y,hy⟩).elim⟩
  · rintro ⟨n,G,_,funG,onto⟩
    refine ⟨n,G,fun y hy => ?_⟩
    obtain ⟨i,hi,hp⟩ := onto y hy
    obtain ⟨z,_,uniq⟩ := funG i hi
    exact ⟨i,hi,hp,fun w hw => (uniq w hw).trans (uniq y hp).symm⟩

theorem finite_def {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} (d : V A f) :
    D A (fun a => FiniteSet (M:=M) (f a)) := by
  unfold FiniteSet Sets.atPair; fo

end
end IU863
