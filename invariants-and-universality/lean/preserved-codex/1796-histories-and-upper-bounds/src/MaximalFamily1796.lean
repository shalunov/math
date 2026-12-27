import GreedyFamilies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {W L U V A r B x : M.obj}

theorem greatest_initial (w : M.WellOrder A r)
    (tr : ∀ i j k, M.mem i A → M.mem j A → M.mem k A →
      M.atPair r i j → M.atPair r j k → M.atPair r i k)
    (sub : M.sub L A) (fip : FIP M W L) :
    ∃ U, Initial M W L A r U ∧ ∀ V, Initial M W L A r V → M.sub V U := by
  obtain ⟨H,h⟩ := M.cut (M.power A) (push L (push W (push A (push r (M.env M.omega)))))
    (fun s => M.sub (s 1) (s 0) ∧
      (∀ B, M.sub B (s 0) → (∃ n, M.mem n (s 5) ∧ M.Equinum B n) →
        ∃ y, M.mem y (s 2) ∧ ∀ z, M.mem z B → M.mem y z) ∧
      ∀ a x, M.mem a (s 0) → ¬M.mem a (s 1) → M.mem x (s 3) → M.atPair (s 4) x a →
        M.mem x (s 0) ∨ Block M (s 5) (s 2) (s 1) (s 4) (s 0) x)
    (by unfold Block; sets16410)
  have val (V) : M.mem V H ↔ Initial M W L A r V := by
    rw [h,M.laws.power_spec]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩
  have start : M.mem L H := (val _).mpr ⟨fun _ a => a,sub,fip,fun _ _ a n => (n a).elim⟩
  let U := M.sUnion H
  have inc (V) (hv : M.mem V H) : M.sub V U :=
    fun _ p => (M.laws.union_spec _ _).mpr ⟨V,hv,p⟩
  refine ⟨U,⟨inc _ start,?_,?_,?_⟩,fun _ a => inc _ ((val _).mpr a)⟩
  · intro z hz
    obtain ⟨V,v,t⟩ := (M.laws.union_spec _ _).mp hz
    exact ((val _).mp v).2.1 _ t
  · intro B s b
    obtain ⟨T,t⟩ := M.relate B H (M.env B) (fun a => M.mem (a 0) (a 1)) (by sets16410)
    change M.Rel B H T M.mem at t
    obtain ⟨V,v,c⟩ := finite_tests b t ⟨L,start⟩ (by
      intro z D hz hd
      obtain ⟨E,he,ze⟩ := (M.laws.union_spec _ _).mp (s _ hz)
      rcases ((val _).mp hd).chain ((val _).mp he) w tr with u|u
      · exact ⟨E,he,ze,fun _ _ a => u _ a⟩
      · exact ⟨D,hd,u _ ze,fun _ _ a => a⟩)
    exact ((val _).mp v).2.2.1 B c b
  · intro a x ha n hx p
    obtain ⟨V,v,t⟩ := (M.laws.union_spec _ _).mp ha
    exact (((val _).mp v).2.2.2 _ _ t n hx p).imp (inc _ v _) (fun d => d.extend (inc _ v))

theorem Initial.insert (u : Initial M W L A r U) (w : M.WellOrder A r)
    (hx : M.mem x A) (nx : ¬M.mem x U) (free : ¬Block M M.omega W L r U x)
    (earlier : ∀ y, M.mem y A → M.atPair r y x →
      M.mem y U ∨ Block M M.omega W L r U y) :
    Initial M W L A r (M.adjoin U x) := by
  have inU : M.sub U (M.adjoin U x) := fun _ h => (M.adjoin_iff _ _ _).mpr (.inl h)
  have low (a) (ha : M.mem a U) : M.mem a L ∨ M.atPair r a x := by
    by_cases h : M.mem a L
    · exact .inl h
    rcases w.trich _ _ (u.2.1 _ ha) hx with e|lt|lt
    · exact (nx (e ▸ ha)).elim
    · exact .inr lt
    · exact (free ((u.2.2.2 _ _ ha h hx lt).resolve_left nx)).elim
  refine ⟨fun _ h => inU _ (u.1 _ h),fun _ h =>
    ((M.adjoin_iff _ _ _).mp h).elim (u.2.1 _) (fun e => e.symm ▸ hx),?_,?_⟩
  · intro B s fin
    obtain ⟨C,c⟩ := M.cut B (M.env U) (fun a => M.mem (a 0) (a 1)) (by sets16410)
    change ∀ a, M.mem a C ↔ M.mem a B ∧ M.mem a U at c
    have cs : M.sub C U := fun _ h => ((c _).mp h).2
    have cf := finite_sub (A := C) (fun _ h => ((c _).mp h).1) fin
    have hit : ∃ y, M.mem y W ∧ M.mem y x ∧ ∀ b, M.mem b C → M.mem y b :=
      Classical.byContradiction (fun n => free ⟨C,cs,cf,fun _ h => low _ (cs _ h),n⟩)
    obtain ⟨y,hy,p,q⟩ := hit
    exact ⟨y,hy,fun a ha => ((M.adjoin_iff _ _ _).mp (s a ha)).elim
      (fun h => q _ ((c _).mpr ⟨ha,h⟩)) (fun e => e.symm ▸ p)⟩
  · intro a y ha h hy lt
    have old : M.mem y U ∨ Block M M.omega W L r U y := by
      rcases (M.adjoin_iff _ _ _).mp ha with t|rfl
      · exact u.2.2.2 _ _ t h hy lt
      · exact earlier y hy lt
    exact old.imp (inU _) (fun b => b.extend inU)

def MaxFIP (M : ZFCModel.{0}) (W U : M.obj) :=
  M.sub U (M.power W) ∧ FIP M W U ∧
    ∀ x, M.sub x W → ¬M.mem x U → ∃ B, M.sub B U ∧ FiniteSet M B ∧
      ¬∃ y, M.mem y W ∧ M.mem y x ∧ ∀ b, M.mem b B → M.mem y b

theorem maximal_fip (s : M.sub L (M.power W)) (a : FIP M W L) :
    ∃ U, M.sub L U ∧ MaxFIP M W U := by
  obtain ⟨r,w,tr⟩ := M.wellorder (M.power W)
  obtain ⟨U,u,b⟩ := greatest_initial w tr s a
  obtain ⟨B,c⟩ := M.cut (M.power W) (push U (push M.omega (push W (push L (M.env r)))))
    (fun t => ¬M.mem (t 0) (t 1) ∧ ¬Block M (t 2) (t 3) (t 4) (t 5) (t 1) (t 0))
    (by unfold Block; sets16410)
  change ∀ x, M.mem x B ↔ M.mem x (M.power W) ∧ ¬M.mem x U ∧ ¬Block M M.omega W L r U x at c
  refine ⟨U,u.1,u.2.1,u.2.2.1,?_⟩
  intro x hx nx
  have p : Block M M.omega W L r U x := by
    apply Classical.byContradiction
    intro k
    obtain ⟨z,hz,least⟩ := w.least B (fun _ h => ((c _).mp h).1)
      ⟨x,(c _).mpr ⟨(M.laws.power_spec _ _).mpr hx,nx,k⟩⟩
    obtain ⟨h,n,f⟩ := (c _).mp hz
    have v := u.insert w h n f (by
      intro y hy lt
      by_cases e : M.mem y U
      · exact .inl e
      exact .inr (Classical.byContradiction fun d => least _ ((c _).mpr ⟨hy,e,d⟩) lt))
    exact n (b _ v _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)))
  obtain ⟨C,h,v,_,d⟩ := p
  exact ⟨C,h,v,d⟩

end IU1796.History
