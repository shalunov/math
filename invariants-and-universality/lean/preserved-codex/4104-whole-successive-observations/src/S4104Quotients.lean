import S4104Readers
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P X O R p F b D j m i t Y U A z o : V}

/-- Descent with a reflected kernel. The output graph is internal even
if the raw quotient has no section in the model. -/
theorem descendFaithfully (H : ZF V) {S T Z : V → Prop} {u v : V}
    (dom : internal T) (g : graph u S T) (ontoU : onto u T) (f : graph v S Z)
    (same : ∀ x y, S x → S y → (kernel u x y ↔ kernel v x y)) :
    ∃ h, graph h T Z ∧ inj h ∧ ∀ y z, val h y z ↔ ∃ x, val u x y ∧ val v x z := by
  obtain ⟨h,gh,e⟩ := descend H dom g ontoU f (by
    rintro x y ⟨z,xz,yz⟩
    exact (same x y (typed g xz).1 (typed g yz).1).mp ⟨z,xz,yz⟩)
  refine ⟨h,gh,?_,e⟩
  intro x y z xz yz
  obtain ⟨r,rx,rz⟩ := (e _ _).mp xz
  obtain ⟨s,sy,sz⟩ := (e _ _).mp yz
  exact (kerEq g rx sy).mp ((same r s (typed g rx).1 (typed g sy).1).mpr ⟨z,rz,sz⟩)

/-- The bijection at a prefix descends to a bijection of the two
successive quotients. It commutes with both actual class maps. -/
theorem liftSuccessiveQuotient (H : ZF V) {T B g q : V}
    (h : ModelBijection (el A) (el B) g)
    (c : QuotientData K i B U q)
    (eq : ∀ x y u v, val g x u → val g y v → (rel T i x y ↔ rel K i u v)) :
    ∃ W p f, QuotientData T i A W p ∧ ModelBijection (el W) (el U) f ∧
      ∀ x y D Z, val g x y → val p x D → val q y Z → val f D Z := by
  obtain ⟨S,s⟩ := H.2.2.2.1 i i
  obtain ⟨v,gv,ev⟩ := chain H h.graph c.2.1
  have lk (x y : V) (hx : x ∈ A) (hy : y ∈ A) :
      kernel v x y ↔ rel T i x y := by
    obtain ⟨u,xu⟩ := total h.graph hx
    obtain ⟨r,yr⟩ := total h.graph hy
    obtain ⟨j,uj⟩ := total c.2.1 (typed h.graph xu).2
    obtain ⟨k,rk⟩ := total c.2.1 (typed h.graph yr).2
    exact (kerEq gv ((ev x j).mpr ⟨u,xu,uj⟩) ((ev y k).mpr ⟨r,yr,rk⟩)).trans
      ((kerEq c.2.1 uj rk).symm.trans ((c.2.2.2.1 u r (typed h.graph xu).2
        (typed h.graph yr).2).trans (eq _ _ _ _ xu yr).symm))
  have he : EquivOnSet A (meet T S) := by
    rw [singletonMeet s]
    refine ⟨fun x hx => ?_,fun x y hx hy e => ?_,fun x y z hx hy hz e l => ?_⟩
    · obtain ⟨t,xt⟩ := total gv hx
      exact (lk _ _ hx hx).mp ⟨t,xt,xt⟩
    · obtain ⟨t,xt,yt⟩ := (lk x y hx hy).mpr e
      exact (lk _ _ hy hx).mp ⟨t,yt,xt⟩
    obtain ⟨t,xt,yt⟩ := (lk x y hx hy).mpr e
    obtain ⟨r,yr,zr⟩ := (lk y z hy hz).mpr l
    exact (lk _ _ hx hz).mp ⟨t,xt,(unique gv yr yt) ▸ zr⟩
  obtain ⟨p,gp,op,kp,ep⟩ := classGraph H he.1 he.2.1 he.2.2
  obtain ⟨W,w'⟩ := internalClassSet H he
  rw [singletonMeet s] at gp op kp ep w'
  have cv : cls (el A) (rel T i) = el W := funext fun x => propext (w' x).symm
  rw [cv] at gp op
  obtain ⟨f,gf,fi,ef⟩ := descendFaithfully H ⟨W,fun _ => Iff.rfl⟩ gp op gv
    (fun x y hx hy => (kp x y hx hy).trans (lk x y hx hy).symm)
  refine ⟨W,p,f,⟨w',gp,op,kp,ep⟩,⟨gf,fi,?_⟩,fun x y D Z xy xd yz =>
    (ef D Z).mpr ⟨x,xd,(ev x Z).mpr ⟨y,xy,yz⟩⟩⟩
  intro Z zu
  obtain ⟨y,yz⟩ := c.2.2.1 Z zu
  obtain ⟨x,xy⟩ := h.onto y (typed c.2.1 yz).1
  obtain ⟨d,xd⟩ := total gp (typed h.graph xy).1
  exact ⟨d,(ef d Z).mpr ⟨x,xd,(ev x Z).mpr ⟨y,xy,yz⟩⟩⟩

theorem Readers.restricted (H : ZF V) (r : Readers X R Q a θ K p D b F)
    {T : V} (obs : Observations Q a θ K) (lifted : OnClasses θ K b T)
    (ot : ord θ) (hi : i ∈ θ) (c : cls (cls (el X) (meet R a)) (meet T i) A) :
    ∃ B g W r' U q f, cls (row Q a) (meet K i) B ∧
      ModelBijection (el A) (el B) g ∧ (∀ x y, val g x y ↔ x ∈ A ∧ val b x y) ∧
      QuotientData T i A W r' ∧ QuotientData K i B U q ∧
      ModelBijection (el W) (el U) f ∧
      ∀ x y S Z, val g x y → val r' x S → val q y Z → val f S Z := by
  obtain ⟨B,g,cb,hg,eg⟩ := r.imageClass H lifted ot (.inl hi) c
  obtain ⟨U,q,u⟩ := restrictedExists H obs hi cb
  obtain ⟨W,r',f,s,iso,comm⟩ := liftSuccessiveQuotient (T:=T) H hg u (by
    intro x y j k xj yk
    obtain ⟨N,n⟩ := H.2.2.2.1 i i
    have e := pulledPrefixMeet (singleSub n hi) r.range.graph lifted.2
      ((eg _ _).mp xj).2 ((eg _ _).mp yk).2
    rw [singletonMeet n,singletonMeet n] at e
    exact e)
  exact ⟨B,g,W,r',U,q,f,cb,hg,eg,s,u,iso,comm⟩

end IU4104.Successive
