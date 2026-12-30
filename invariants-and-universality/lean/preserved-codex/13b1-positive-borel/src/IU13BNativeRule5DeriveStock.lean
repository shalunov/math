import IU13BNativeRule5LowerBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


/- SupportMap and SupportStock use the definitions of
RelayExtenderSupportFamilyNative at e6547f07c0a1db313632dc46dc61242e8cc46272.
Both the roster and a common range for its rows are built below δ. -/
def SupportMap (V : ZFCModel.{0}) (f D A : V.obj) :=
  (∀ p, V.mem p f → ∃ i a, V.mem i D ∧ V.mem a A ∧ p = V.ordered i a) ∧
  (∀ i, V.mem i D → ∃ a, V.mem a A ∧ V.atPair f i a ∧
    ∀ b, V.mem b A → V.atPair f i b → b = a)

theorem supportMap_iff {f D A : V.obj} :
    SupportMap V f D A ↔ V.Map f D A := by
  constructor
  · intro h
    have r : V.Rel D A f (V.atPair f) := ⟨h.1,fun _ _ _ _ => Iff.rfl⟩
    exact (r.map h.2).1
  · intro h
    refine ⟨?_,fun i hi => ⟨_,(h.2 _ hi).1,(h.2 _ hi).2,fun _ _ p => (map_at h p).symm⟩⟩
    intro p pp
    obtain ⟨x,hx,rfl⟩ := h.1 _ pp
    exact ⟨x,_,hx,(h.2 _ hx).1,rfl⟩

def SupportStock (V : ZFCModel.{0}) (n κ D : V.obj) :=
  ∀ f, V.mem f D ↔ SupportMap V f n κ

theorem limit_rank_product_object {δ H A B P : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (ar : V.mem A (V.app H δ)) (br : V.mem B (V.app H δ)) (pr : V.Product A B P) :
    V.mem P (V.app H δ) := by
  have u := rank_union_mem d h (rank_pair_mem d h ar br)
  apply rank_subset_mem h (rank_power_mem d h (rank_power_mem d h u))
  intro t ht
  obtain ⟨x,y,hx,hy,rfl⟩ := (pr _).mp ht
  have l : V.mem x (V.sUnion (V.pair A B)) :=
    (V.laws.union_spec _ _).mpr ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have r : V.mem y (V.sUnion (V.pair A B)) :=
    (V.laws.union_spec _ _).mpr ⟨B,(V.laws.pair_spec _ _ _).mpr (.inr rfl),hy⟩
  apply (V.laws.power_spec _ _).mpr
  intro a ha
  apply (V.laws.power_spec _ _).mpr
  intro b hb
  rcases (V.laws.pair_spec _ _ _).mp ha with e|e <;> rw [e] at hb <;>
    rcases (V.laws.pair_spec _ _ _).mp hb with f|f <;> rw [f] <;> assumption

theorem derived_edge_mem {A f x y : V.obj} (tr : V.isTrans A)
    (fr : V.mem f A) (edge : V.atPair f x y) : V.mem y A := by
  have p := tr _ fr _ edge
  have q := tr _ p (V.pair x y) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ q y ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

/-- A single internal family of all finite powers of K. Its range
W also contains every element of each row. -/
theorem derived_support_roster {δ H K : V.obj} (d : Inaccessible V δ) (h : levels V δ H)
    (kr : V.mem K (V.app H δ)) :
    ∃ N W, V.mem N (V.app H δ) ∧ V.mem W (V.app H δ) ∧ V.Map N V.omega W ∧
      (∀ n, V.mem n V.omega → V.sub (V.app N n) W) ∧
      ∀ n, V.mem n V.omega → SupportStock V n K (V.app N n) := by
  obtain ⟨P,p⟩ := V.cartesian V.omega K
  let C := V.power P
  have ωr := rank_omega_mem d h
  have cr := rank_power_mem d h (limit_rank_product_object d h ωr kr p)
  obtain ⟨R,r⟩ := V.relate V.omega (V.power C) (V.env K)
    (fun s => SupportStock V (s 0) (s 2) (s 1)) (by unfold SupportStock SupportMap; sets16410)
  change V.Rel V.omega (V.power C) R (fun n A => SupportStock V n K A) at r
  obtain ⟨N,m,rows⟩ := select r (by
    intro n nw
    obtain ⟨A,a⟩ := V.map_space n K
    refine ⟨A,(V.laws.power_spec _ _).mpr ?_,fun f => (a f).trans supportMap_iff.symm⟩
    intro f fa
    apply (V.laws.power_spec _ _).mpr
    intro z zf
    obtain ⟨i,x,ii,xk,eq⟩ := (supportMap_iff.mpr ((a _).mp fa)).1 _ zf
    exact (p z).mpr ⟨i,x,V.omega_ord.1 _ nw _ ii,xk,eq⟩)
  let W := V.sUnion (V.pair C (V.power C))
  have wr : V.mem W (V.app H δ) := rank_union_mem d h (rank_pair_mem d h cr (rank_power_mem d h cr))
  have nm : V.Map N V.omega W := ⟨m.1,fun n nw => ⟨(V.laws.union_spec _ _).mpr
    ⟨V.power C,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(m.2 _ nw).1⟩,(m.2 _ nw).2⟩⟩
  refine ⟨N,W,rank_map_mem d h ωr wr nm,wr,nm,?_,rows⟩
  intro n nw z zn
  exact (V.laws.union_spec _ _).mpr ⟨C,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.power_spec _ _).mp (m.2 _ nw).1 _ zn⟩

end IU13B1.RankClock.Rule5
