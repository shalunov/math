import IU13BGmRun

/-! Fixed legal input streams can themselves be played by internal
strategies. This gives responses for every real or pair of reals in M. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}

theorem truncate (h : M.mem n M.omega) (x : M.obj) :
    ∃ a, real M a ∧ part M n x a := by
  obtain ⟨a,r⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by int16410)
  exact ⟨a,(M.laws.power_spec _ _).mpr (fun _ p => M.omega_ord.1 _ h _ ((r _).mp p).1),r⟩

theorem fixed (M : ZFCModel.{u}) (z : M.obj) :
    ∃ S, ∀ i n, M.mem i M.omega → M.mem n M.omega → ∀ x e u v,
      (playBit M S i n x e u v ↔ M.mem i z) := by
  obtain ⟨P,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,q⟩ := M.cartesian P P
  obtain ⟨S,t⟩ := M.relate M.omega Q (M.env z)
    (fun s => M.mem (s 0) (s 2)) (by int16410)
  change M.Rel M.omega Q S (fun i _ => M.mem i z) at t
  refine ⟨S,?_⟩
  intro i n hi hn x e u v
  constructor
  · rintro ⟨_,_,_,_,_,_,r,_,_,_,_,_,_,_,l⟩
    obtain ⟨j,w,_,hw,h⟩ := t.1 _ l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
    exact (t.2 _ _ hi hw).mp l
  · intro k
    obtain ⟨a,ha,t₁⟩ := truncate hn x
    obtain ⟨b,hb,t₂⟩ := truncate hi e
    obtain ⟨c,hc,t₃⟩ := truncate hi u
    obtain ⟨d,hd,t₄⟩ := truncate hi v
    have a₁ := (p _).mpr ⟨a,b,ha,hb,rfl⟩
    have a₂ := (p _).mpr ⟨c,d,hc,hd,rfl⟩
    exact ⟨a,b,c,d,_,_,_,t₁,t₂,t₃,t₄,rfl,rfl,rfl,
      (t.2 _ _ hi ((q _).mpr ⟨_,_,a₁,a₂,rfl⟩)).mpr k⟩

theorem real_ext {a b : M.obj} (p : real M a) (q : real M b) (z : same M M.omega a b) :
    a = b :=
  M.laws.ext _ _ fun i => ⟨fun h => (z i ((M.laws.power_spec _ _).mp p _ h)).mp h,
    fun h => (z i ((M.laws.power_spec _ _).mp q _ h)).mpr h⟩

def againstI (M : ZFCModel.{u}) (S x e u v : M.obj) :=
  ∀ i, M.mem i M.omega → followsI M S i x e u v

def againstII (M : ZFCModel.{u}) (H U V x e u v : M.obj) :=
  ∀ i, M.mem i M.omega → followsII M H U V i x e u v

theorem responseI (S : M.obj) (he : real M e) (hu : real M u) (hv : real M v) :
    ∃ x, real M x ∧ againstI M S x e u v := by
  obtain ⟨H,h⟩ := fixed M e
  obtain ⟨U,a⟩ := fixed M u
  obtain ⟨V,b⟩ := fixed M v
  obtain ⟨x,r,s,t,hx,hr,hs,ht,p⟩ := full_run M S H U V
  have eq (i) (hi : M.mem i M.omega) :
      (M.mem i r ↔ M.mem i e) ∧ (M.mem i s ↔ M.mem i u) ∧ (M.mem i t ↔ M.mem i v) := by
    obtain ⟨_,_,rfl,l,m,n⟩ := p _ hi
    have z := M.laws.infinity.1.2 _ hi
    exact ⟨l.trans (h _ _ hi z _ _ _ _),m.trans (a _ _ hi z _ _ _ _),
      n.trans (b _ _ hi z _ _ _ _)⟩
  have re := real_ext hr he (fun _ i => (eq _ i).1)
  have su := real_ext hs hu (fun _ i => (eq _ i).2.1)
  have tv := real_ext ht hv (fun _ i => (eq _ i).2.2)
  subst r s t
  exact ⟨x,hx,fun _ hi => (p _ hi).1⟩

theorem responseII (H U V : M.obj) (hx : real M x) :
    ∃ e u v, real M e ∧ real M u ∧ real M v ∧ againstII M H U V x e u v := by
  obtain ⟨S,t⟩ := fixed M x
  obtain ⟨y,e,u,v,hy,he,hu,hv,p⟩ := full_run M S H U V
  have eq := real_ext hy hx (fun i hi => (p i hi).1.trans (t i i hi hi _ _ _ _))
  subst y
  exact ⟨e,u,v,he,hu,hv,fun _ hi => (p _ hi).2⟩

theorem real_omega (M : ZFCModel.{u}) : real M M.omega :=
  (M.laws.power_spec _ _).mpr (fun _ t => t)

end IU13B.ModelBT.Wadge
