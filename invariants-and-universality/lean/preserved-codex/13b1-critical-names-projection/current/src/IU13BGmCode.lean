import IU13BGmCoordinates

/-! A fixed internal numbering of finite history tokens suffices for
every game. Each strategy bit table is recovered from a single real. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {T D J K d a b : M.obj}

theorem short_reals (M : ZFCModel.{u}) :
    ∃ D, M.AtMost D M.omega ∧ ∀ a, M.mem a D ↔ ∃ n, M.mem n M.omega ∧ M.sub a n := by
  obtain ⟨D,p⟩ := M.cut (M.power M.omega) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ M.sub (s 0) n) (by sets16410)
  have r (a) : M.mem a D ↔ ∃ n, M.mem n M.omega ∧ M.sub a n := by
    refine ⟨fun h => ((p _).mp h).2,fun h => (p _).mpr ⟨?_,h⟩⟩
    obtain ⟨n,hn,l⟩ := h
    exact (M.laws.power_spec _ _).mpr (fun _ q => M.omega_ord.1 _ hn _ (l _ q))
  obtain ⟨F,w,c⟩ := count_words M
  obtain ⟨R,q⟩ := M.relate D F (M.env M.empty)
    (fun s => ∀ i, M.mem i (s 0) ↔ M.atPair (s 1) i (s 2)) (by int16410)
  change M.Rel D F R (fun a f => ∀ i, M.mem i a ↔ M.atPair f i M.empty) at q
  refine ⟨D,trans (disjoint_codes q ?_ ?_) c,r⟩
  · intro a ha
    obtain ⟨n,hn,l⟩ := (r _).mp ha
    obtain ⟨B,e⟩ := M.relate n M.omega (push a (M.env M.empty))
      (fun s => M.mem (s 0) (s 2) ↔ s 1 = s 3) (by int16410)
    change M.Rel n M.omega B (fun i j => M.mem i a ↔ j = M.empty) at e
    obtain ⟨f,m,t⟩ := select e (fun i _ => by
      by_cases h : M.mem i a
      · exact ⟨_,M.laws.infinity.1.1,fun _ => rfl,fun _ => h⟩
      · exact ⟨_,M.laws.infinity.1.2 _ M.laws.infinity.1.1,fun v => (h v).elim,
          fun v => (M.succ_ne _ v).elim⟩)
    refine ⟨f,(w _).mpr ⟨n,hn,m⟩,?_⟩
    intro i
    constructor
    · intro h
      have s := (m.2 _ (l i h)).2
      rw [(t _ (l _ h)).mp h] at s
      exact s
    · exact fun h => (t i (pair_domain m h).1).mpr (map_at m h)
  · intro a b f _ _ _ u v
    exact M.laws.ext _ _ (fun j => (u j).trans (v j).symm)

theorem count_product (p : M.Product J K T) (a : M.AtMost J M.omega)
    (b : M.AtMost K M.omega) : M.AtMost T M.omega := by
  obtain ⟨R,r⟩ := M.cartesian M.omega M.omega
  exact trans (product_bound p r a b) (square ⟨M.omega_card,.inl rfl⟩ r)

theorem histories (M : ZFCModel.{u}) :
    ∃ T, M.AtMost T M.omega ∧ ∀ S later, token M M.omega S later → M.sub S T := by
  obtain ⟨D,d,r⟩ := short_reals M
  obtain ⟨P,p⟩ := M.cartesian D D
  obtain ⟨Q,q⟩ := M.cartesian P P
  obtain ⟨T,t⟩ := M.cartesian M.omega Q
  have g := count_product p d d
  refine ⟨T,count_product t (M.refl_bound _) (count_product q g g),?_⟩
  intro S later k z hz
  obtain ⟨i,n,a,b,c,e,_,_,_,hi,u,s,l,w,v,rfl,rfl,rfl,rfl⟩ := k _ hz
  have hn : M.mem n M.omega := by
    rcases u with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact M.laws.infinity.1.2 _ hi
    · exact hi
  have x := (p _).mpr ⟨a,b,(r _).mpr ⟨n,hn,s⟩,(r _).mpr ⟨i,hi,l⟩,rfl⟩
  have y := (p _).mpr ⟨c,e,(r _).mpr ⟨i,hi,fun _ h => l _ (w _ h)⟩,
    (r _).mpr ⟨i,hi,fun _ h => l _ (v _ h)⟩,rfl⟩
  exact (t _).mpr ⟨i,_,hi,(q _).mpr ⟨_,_,x,y,rfl⟩,rfl⟩

def coded (M : ZFCModel.{u}) (d S x : M.obj) :=
  real M x ∧ ∀ t, M.mem t S ↔ ∃ i, M.atPair d t i ∧ M.mem i x

theorem code_table (h : M.Map d T M.omega) (k : M.InjOn d T) (s : M.sub S T) :
    ∃ x, coded M d S x := by
  obtain ⟨x,g⟩ := M.cut M.omega (push d (M.env S))
    (fun s => ∃ t, M.mem t (s 2) ∧ M.atPair (s 1) t (s 0)) (by int16410)
  change ∀ i, M.mem i x ↔ M.mem i M.omega ∧ ∃ t, M.mem t S ∧ M.atPair d t i at g
  refine ⟨x,(M.laws.power_spec _ _).mpr (fun _ e => ((g _).mp e).1),?_⟩
  intro t
  constructor
  · intro u
    obtain ⟨hi,q⟩ := h.2 _ (s t u)
    exact ⟨_,q,(g _).mpr ⟨hi,t,u,q⟩⟩
  · rintro ⟨i,r,j⟩
    obtain ⟨_,z,u,q⟩ := (g i).mp j
    exact (k _ _ (s _ u) (pair_domain h r).1 ((map_at h q).trans (map_at h r).symm)) ▸ u

theorem strategy_reals (M : ZFCModel.{u}) :
    ∃ T d, M.Map d T M.omega ∧ M.InjOn d T ∧ ∀ W A,
      (∀ S, winsI M W A S → ∃ x, coded M d S x) ∧
      (∀ H U V, winsII M W A H U V → ∃ a b c, coded M d H a ∧ coded M d U b ∧ coded M d V c) := by
  obtain ⟨T,⟨d,h,k⟩,q⟩ := histories M
  refine ⟨T,d,h,k,fun _ _ => ⟨fun _ s => code_table h k (q _ _ s.1),?_⟩⟩
  intro H U V l
  have t := q _ _ l.1
  obtain ⟨a,i⟩ := code_table h k t
  obtain ⟨b,j⟩ := code_table h k (S := U) (fun _ e => t _ (l.2.1 _ e))
  obtain ⟨c,p⟩ := code_table h k (S := V) (fun _ e => t _ (l.2.2.1 _ e))
  exact ⟨a,b,c,i,j,p⟩

end IU13B.ModelBT.Wadge
