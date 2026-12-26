import IU225Orbits
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {U d a b a' b' : M.obj} {y : N M}
def Fibre (U d : M.obj) (y i : N M) := Has U i ∧ val M d i = y
def Upper (a : M.obj) (base : Real M) (P : N M → Prop) (r : Real M) :=
  TLe base r ∧ ∀ i, P i → ∀ x : Real M, get a i = degree x → TLe x r
def Least (a : M.obj) (base : Real M) (P : N M → Prop) (r : Real M) :=
  Upper a base P r ∧ ∀ z, Upper a base P z → TLe r z

theorem sameDegree {r s : Real M} (e : degree r = degree s) : TLe r s :=
  ((degree_eq _ _).mp e).1

/-- Internal induction along a coded bound on the fibre. This proof
uses one degree representative at each binary join, never a section. -/
theorem finiteJoin (t : Match A B U d) (u : Rows A a) (hy : B.Pos y) :
    ∃ r, Least a (B.baseAt (lo y)) (Fibre U d y) r := by
  obtain ⟨n,f,bnd,inj⟩ := t.finite y hy
  let c := B.baseAt (lo y)
  let P := fun k i => Fibre U d y i ∧ val M f i < k
  have step (k : N M) : ∃ r, Least a c (P k) r := by
    apply D.ind (r:=fun k => ∃ r, Least a c (P k) r) _ _ _ k
    · unfold Least Upper P Fibre Has; wfo
    · exact ⟨c,⟨TLe.refl _,fun _ h => (lt0 _ h.2).elim⟩,fun _ e => e.1⟩
    rintro k ⟨r,hr,lr⟩
    have sub (z) (h : Upper a c (P (S k)) z) : Upper a c (P k) z :=
      ⟨h.1,fun i hi => h.2 i ⟨hi.1,ltS.mpr (.inr hi.2)⟩⟩
    by_cases h : ∃ i, Fibre U d y i ∧ val M f i = k
    · obtain ⟨i,hi,e⟩ := h
      obtain ⟨x,hx⟩ := u _ (t.sub i hi.1)
      refine ⟨join r x,⟨hr.1.trans (join_l _ _),?_⟩,?_⟩
      · intro j hj z hz
        rcases ltS.mp hj.2 with l|l
        · have ij := inj i j hi hj.1 (e.trans l.symm)
          subst j
          exact (sameDegree (hz.symm.trans hx)).trans (join_r _ _)
        · exact (hr.2 _ ⟨hj.1,l⟩ _ hz).trans (join_l _ _)
      · intro z hz
        exact join_le (lr z (sub z hz)) (hz.2 _ ⟨hi,ltS.mpr (.inl e)⟩ x hx)
    · refine ⟨r,⟨hr.1,?_⟩,fun z hz => lr z (sub z hz)⟩
      intro j hj
      exact hr.2 _ ⟨hj.1,(ltS.mp hj.2).resolve_left fun e => h ⟨j,hj.1,e⟩⟩
  have e : P n = Fibre U d y := funext fun i => propext
    ⟨And.left,fun h => ⟨h,bnd i h⟩⟩
  have z := step n
  rwa [e] at z

def JoinAt (B : ListCode M) (U d a : M.obj) (y : N M) (z : M.obj) :=
  ∃ r : Real M, z = degree r ∧ Least a (B.baseAt (lo y)) (Fibre U d y) r
def Decodes (B : ListCode M) (U d a b : M.obj) :=
  ∀ y, B.Pos y → JoinAt B U d a y (get b y)
theorem joinAt_unique {z v : M.obj} (u : JoinAt B U d a y z)
    (w : JoinAt B U d a y v) : z = v := by
  obtain ⟨r,rfl,h,l⟩ := u
  obtain ⟨s,rfl,k,j⟩ := w
  exact (degree_eq r s).mpr ⟨l _ k,j _ h⟩

theorem decodesD {Γ : Type u} {C : Ctx M Γ} {a b : Γ → M.obj}
    (B : ListCode M) (U d : M.obj) (ha : V C a) (hb : V C b) :
    D C (fun t => Decodes B U d (a t) (b t)) := by
  unfold Decodes JoinAt Least Upper Fibre Has ListCode.baseAt
  wfo

theorem decode (t : Match A B U d) (u : Rows A a) :
    ∃ b, Decodes B U d a b := by
  let f := fun y => pick M.empty (JoinAt B U d a y)
  obtain ⟨b,h⟩ := seq_exists M (f:=f) (by
    unfold f; apply V.pick (V.const _)
    unfold JoinAt Least Upper Fibre Has ListCode.baseAt
    wfo)
  refine ⟨b,fun y hy => ?_⟩
  obtain ⟨r,l⟩ := finiteJoin t u hy
  have k : JoinAt B U d a y (degree r) := ⟨r,rfl,l⟩
  unfold get
  rw [h,show f y = degree r from pick_spec k (fun _ v => joinAt_unique v k)]
  exact k

theorem Decodes.rows (h : Decodes B U d a b) : Rows B b := by
  intro y hy
  obtain ⟨r,e,_⟩ := h y hy
  exact ⟨r,e⟩

theorem descent (t : Match A B U d) (e : Align A a a')
    (v : Decodes B U d a b) (v' : Decodes B U d a' b') : Align B b b' := by
  obtain ⟨g,u,w⟩ := e
  obtain ⟨h,l,k⟩ := t.equiv g u
  obtain ⟨f,j,_,right⟩ := u.inverse
  refine ⟨h,l,fun y hy => ?_⟩
  obtain ⟨r,p,hr,lr⟩ := v y hy
  obtain ⟨s,q,hs,ls⟩ := v' _ (l.maps y hy)
  rw [p,q,degree_eq]
  constructor
  · apply lr
    refine ⟨by rw [← l.same y hy]; exact hs.1,?_⟩
    rintro i ⟨hi,di⟩ x hx
    apply hs.2 (g i) ⟨t.stable _ u i hi,(k i hi).trans (congrArg h di)⟩ x
    exact (w i (t.sub _ hi)).symm.trans hx
  · apply ls
    refine ⟨by rw [l.same y hy]; exact hr.1,?_⟩
    rintro i ⟨hi,di⟩ x hx
    have a0 := t.sub _ hi
    have a1 := t.stable f j i hi
    have eq : val M d (f i) = y := by
      apply l.inj _ _ (t.maps _ a1) hy
      rw [← k _ a1,right _ a0,di]
    apply hr.2 _ ⟨a1,eq⟩ x
    rw [w _ (t.sub _ a1),right _ a0,hx]
end IU225
