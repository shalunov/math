import ExtendAction16412

/-! A countable diagram records products, pairs which disagree at every point,
and a partial graph of prescribed values. Choose one realization per code. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {L R C v J W D H F : M.obj}

def Fits (N : ZFCModel.{u}) (m K L R C v : N.obj) : Prop :=
  N.sub C v ∧
  (∀ p i j k, p = N.ordered i j → N.atPair L p k →
    ∃ a b c, N.atPair v i a ∧ N.atPair v j b ∧ N.atPair v k c ∧ MulAt N m a b c) ∧
  ∀ i j, N.atPair R i j →
    ∃ a b, N.atPair v i a ∧ N.atPair v j b ∧
      ∀ z w, N.mem z K → N.atPair a z w → ¬ N.atPair b z w

def Realizes (N : ZFCModel.{u}) (m K d v : N.obj) : Prop :=
  ∃ l r c t, d = N.ordered t c ∧ t = N.ordered l r ∧ Fits N m K l r c v

def diagrams (N : ZFCModel.{u}) (L R C : N.obj) := N.ordered (N.ordered L R) C

structure Book (P : GroupCode M) (J W D H F : M.obj) : Prop where
  graphs : ∀ f, M.mem f F ↔ M.Map f M.omega P.carrier
  chosen : M.Map H D F
  shape : ∀ d, M.mem d D → ∃ j c, M.mem j J ∧ M.sub c W ∧ d = M.ordered j c
  codes : ∀ L R C v, M.mem (M.ordered L R) J → M.sub C W →
    M.Map v M.omega P.carrier → Fits M P.mul M.K L R C v →
    M.mem (diagrams M L R C) D ∧ Fits M P.mul M.K L R C (M.app H (diagrams M L R C))

theorem choose_book (P : GroupCode M) (J W : M.obj) : ∃ D H F, Book P J W D H F := by
  obtain ⟨Z,hZ⟩ := M.cartesian J (M.power W)
  obtain ⟨F,hF⟩ := M.map_space M.omega P.carrier
  obtain ⟨D,hD⟩ := M.cut Z (push F (push P.mul (M.env M.K)))
    (fun s => ∃ v, M.mem v (s 1) ∧ Realizes M (s 2) (s 3) (s 0) v)
    (by unfold Realizes Fits MulAt; sets16410)
  obtain ⟨t,ht⟩ := M.relate D F (push P.mul (M.env M.K))
    (fun s => Realizes M (s 2) (s 3) (s 0) (s 1))
    (by unfold Realizes Fits MulAt; sets16410)
  change M.Rel D F t (Realizes M P.mul M.K) at ht
  obtain ⟨H,hH,h⟩ := select ht fun _ hx => ((hD _).mp hx).2
  refine ⟨D,H,F,hF,hH,?_,?_⟩
  · intro d hd
    obtain ⟨j,c,hj,hc,e⟩ := (hZ _).mp ((hD _).mp hd).1
    exact ⟨j,c,hj,(M.laws.power_spec _ _).mp hc,e⟩
  intro L R C v hJ hW hv fit
  have hd : M.mem (diagrams M L R C) D := (hD _).mpr
    ⟨(hZ _).mpr ⟨_,_,hJ,(M.laws.power_spec _ _).mpr hW,rfl⟩,v,(hF _).mpr hv,
      L,R,C,_,rfl,rfl,fit⟩
  obtain ⟨l,r,c,b,e,rfl,a⟩ := h _ hd
  obtain ⟨ep,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ep
  exact ⟨hd,a⟩

def Step (N : ZFCModel.{u}) (H ω A z : N.obj) : Prop :=
  ∃ d t c v n, d = N.ordered t c ∧ N.AtMost c ω ∧
    (∀ i x, N.atPair c i x → N.mem x A) ∧ N.atPair H d v ∧ N.atPair v n z

theorem Book.step_size {A B t} (h : Book P J W D H F)
    (hw : M.Product M.omega P.carrier W)
    (hj : M.AtMost J M.K) (hk : M.CountablePower M.K)
    (ht : M.Rel (M.power P.carrier) P.carrier t (Step M H M.omega))
    (ha : M.sub A P.carrier) (hs : M.AtMost A M.K)
    (hb : Slice M P.carrier t A B)
    :
    M.AtMost B M.K := by
  have hi := M.laws.K_spec.1
  have le := sub_bound (M := M) (omega_sub hi)
  obtain ⟨V,hV⟩ := M.cartesian M.omega A
  obtain ⟨S,hS⟩ := M.cut (M.power V) (M.env M.omega)
    (fun s => M.AtMost (s 0) (s 1)) (by sets16410)
  have bound := countable_family (M := M) hi hk (prod_le (M := M) hi hV le hs) (S := S)
    fun _ hx => ⟨(M.laws.power_spec _ _).mp ((hS _).mp hx).1,((hS _).mp hx).2⟩
  obtain ⟨Y,hY⟩ := M.cartesian J S
  obtain ⟨X,hX⟩ := M.cartesian Y M.omega
  obtain ⟨r,hr⟩ := M.relate B X (M.env H)
    (fun s => ∃ d n v, s 1 = M.ordered d n ∧ M.atPair (s 2) d v ∧ M.atPair v n (s 0))
    (by sets16410)
  change M.Rel B X r (fun z p => ∃ d n v, p = M.ordered d n ∧ M.atPair H d v ∧ M.atPair v n z) at hr
  refine trans (M := M) (disjoint_codes hr ?_ ?_)
    (prod_le (M := M) hi hX (prod_le (M := M) hi hY hj bound) le)
  · intro z hz
    obtain ⟨hm,he⟩ := (hb _).mp hz
    obtain ⟨d,j,c,v,n,rfl,cc,p,a,b⟩ := (ht.2 _ _ ((M.laws.power_spec _ _).mpr ha) hm).mp he
    obtain ⟨j',c',m,w,eq⟩ := h.shape _ (pair_domain h.chosen a).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    have sc : M.sub c V := by
      intro x hx
      obtain ⟨i,y,hy,_,rfl⟩ := (hw _).mp (w _ hx)
      exact (hV _).mpr ⟨i,y,hy,p _ _ hx,rfl⟩
    have hn := (pair_domain ((h.graphs _).mp (pair_domain h.chosen a).2) b).1
    exact ⟨_,(hX _).mpr ⟨_,_,(hY _).mpr ⟨_,_,m,(hS _).mpr
      ⟨(M.laws.power_spec _ _).mpr sc,cc⟩,rfl⟩,hn,rfl⟩,_,_,_,rfl,a,b⟩
  · rintro x z _ _ _ _ ⟨d,n,v,rfl,a,b⟩ ⟨d',n',v',e,a',b'⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    have ev := (map_at h.chosen a).symm.trans (map_at h.chosen a')
    subst v'
    have hv := (h.graphs _).mp (pair_domain h.chosen a).2
    exact (map_at hv b).symm.trans (map_at hv b')

end IU16410.Spectrum
