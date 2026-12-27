import AllRanks1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Internal finite exponentiation, including every nonstandard finite arity. -/
theorem finite_rows {a : M.obj} (h : M.InfiniteCard a) :
    ∀ n, M.mem n M.omega → ∀ S, (∀ f, M.mem f S ↔ M.Map f n a) → M.AtMost S a := by
  refine M.induct (M.env a) (fun s => ∀ S, (∀ f, M.mem f S ↔ M.Map f (s 0) (s 1)) →
    M.AtMost S (s 1)) (by sets16410) ?_ ?_
  · intro S hs
    have z : M.mem M.empty a := h.2.elim (fun e => e.symm ▸ M.laws.infinity.1.1)
      (fun e => h.1.1.1 _ e _ M.laws.infinity.1.1)
    refine ZFCModel.trans (sub_bound ?_) (single_bound (z := M.empty) z)
    intro f hf
    apply (singleton_read _ _ _).mpr
    apply M.laws.ext
    intro x
    constructor
    · intro t
      obtain ⟨i,hi,_⟩ := ((hs _).mp hf).1 _ t
      exact (M.laws.empty_spec _ hi).elim
    exact fun t => (M.laws.empty_spec _ t).elim
  intro n _ ih S hs
  change ∀ f, M.mem f S ↔ M.Map f (M.succ n) a at hs
  obtain ⟨U,w⟩ := M.map_space n a
  obtain ⟨P,p⟩ := M.cartesian U a
  refine ZFCModel.trans (B := P) ?_ (prod_size h p (ih U w) (M.refl_bound _))
  obtain ⟨D,d⟩ := M.relate S P (M.env n) (fun s =>
    ∃ g x, s 1 = M.ordered g x ∧ M.atPair (s 0) (s 2) x ∧ M.sub g (s 0)) (by sets16410)
  change M.Rel S P D (fun f z =>
    ∃ g x, z = M.ordered g x ∧ M.atPair f n x ∧ M.sub g f) at d
  apply disjoint_codes d
  · intro f hf
    have m := (hs _).mp hf
    have u : M.sub n (M.succ n) := fun _ e => (M.mem_succ _ _).mpr (.inl e)
    obtain ⟨g,k,r⟩ := restrict_graph m u (fun _ e => (m.2 _ (u _ e)).1)
    have q := m.2 n ((M.mem_succ _ _).mpr (.inr rfl))
    refine ⟨_,prod_hit p ((w _).mpr k) q.1,_,_,rfl,q.2,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := k.1 _ hx
    rw [r _ hi]
    exact (m.2 _ (u _ hi)).2
  rintro f g z hf hg hz ⟨l,x,rfl,j,s⟩ ⟨m,y,e,q,t⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨k,b,hk,_,v⟩ := (p _).mp hz
  obtain ⟨rfl,rfl⟩ := ordered_inj v
  have mf := (hs _).mp hf
  have mg := (hs _).mp hg
  apply map_unique mf mg
  intro i hi
  rcases (M.mem_succ _ _).mp hi with a|rfl
  · have u := ((w _).mp hk).2 _ a
    exact (map_at mf (s _ u.2)).trans (map_at mg (t _ u.2)).symm
  exact (map_at mf j).trans (map_at mg q).symm

def Rows (M : ZFCModel.{0}) (a S : M.obj) :=
  ∀ f, M.mem f S ↔ ∃ n, M.mem n M.omega ∧ M.Map f n a

theorem rows_exist (M : ZFCModel.{0}) (a : M.obj) : ∃ S, Rows M a S := by
  obtain ⟨P,p⟩ := M.cartesian M.omega a
  obtain ⟨S,s⟩ := M.cut (M.power P) (push M.omega (M.env a))
    (fun u => ∃ n, M.mem n (u 1) ∧ M.Map (u 0) n (u 2)) (by sets16410)
  refine ⟨S,fun f => ⟨fun hf => ((s _).mp hf).2,fun e => (s _).mpr ⟨?_,e⟩⟩⟩
  obtain ⟨n,hn,m⟩ := e
  apply (M.laws.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := m.1 _ ht
  exact prod_hit p (M.omega_ord.1 _ hn _ hi) (m.2 _ hi).1

theorem rows_bound {a S : M.obj} (h : M.InfiniteCard a) (e : Rows M a S) : M.AtMost S a := by
  obtain ⟨r,w⟩ := M.relate M.omega S (M.env a) (fun s => M.Map (s 1) (s 0) (s 2)) (by sets16410)
  change M.Rel M.omega S r (fun n f => M.Map f n a) at w
  refine cover_bound (r := r) h (omega_le h) ?_ ?_
  · intro x hx
    obtain ⟨n,hn,m⟩ := (e _).mp hx
    exact ⟨n,hn,(w.2 _ _ hn hx).mpr m⟩
  intro n hn F u
  apply finite_rows h _ hn F
  intro f
  rw [u]
  exact ⟨fun v => (w.2 _ _ hn v.1).mp v.2,fun m =>
    let k := (e _).mpr ⟨_,hn,m⟩
    ⟨k,(w.2 _ _ hn k).mpr m⟩⟩

end IU1796.Lower
