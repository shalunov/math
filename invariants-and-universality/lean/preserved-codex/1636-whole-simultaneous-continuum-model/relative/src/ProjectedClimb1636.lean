import ProjectedChain1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

def Rises (V : ZFCModel.{0}) (A L : V.obj) :=
  V.Map L A V.omegaTwo ∧ ∀ i, V.mem i A → ∀ j, V.mem j i → V.mem (V.ev L j) (V.ev L i)

variable {H : V.obj → V.obj → V.obj → Prop}
theorem climb (d : Coded V Q) (cl : ClosedAt Q V.omegaOne) (a : Advance Q H)
    (hq : Q.valid q) (ht : V.mem t V.omegaTwo) (o : V.Ordinal A) (s : V.AtMost A V.omegaOne) :
    ∃ w L, Refines Q w q ∧ Rises V A L ∧
      ∀ i, V.mem i A → V.mem t (V.ev L i) ∧ H w t (V.ev L i) ∧
        ∀ j, V.mem j i → H w (V.ev L j) (V.ev L i) := by
  obtain ⟨X,k,e⟩ := place_set d a q t
  have r : Internal2 V (Progress Q H) := by
    intro W J _ _ x y
    exact (refinesDP d (fieldDF V false y) (fieldDF V false x)).both
      ((DP.mem (fieldDF V true x) (fieldDF V true y)).both
        (a.formula (fieldDF V false y) (fieldDF V true x) (fieldDF V true y)))
  obtain ⟨f,m,v⟩ := ascent (X:=X) r o s (by
    intro S sub b u
    obtain ⟨w,z,l,i,j,p,h⟩ := rise d cl a hq ht b (fun _ t => k _ (sub _ t)) u
    exact ⟨_,e _ _ l i j p,h⟩)
  obtain ⟨Y,g,b⟩ := image_sub (F:=V.ev f) (fun j => (DF.const _ _).ev j) A X (fun _ i => ev_mem m i)
  have place (i) (hi : V.mem i A) := k _ (ev_mem m hi)
  have proj (x) (hx : V.mem x Y) : Refines Q (π₀ V x) q := by
    obtain ⟨i,hi,rfl⟩ := (g _).mp hx
    exact (place i hi).1
  obtain ⟨w,l,z⟩ := common_floor (H:=H) d cl hq (IU16410.ZFCModel.trans b s) proj (by
    intro x y hx hy
    obtain ⟨i,hi,rfl⟩ := (g _).mp hx
    obtain ⟨j,hj,rfl⟩ := (g _).mp hy
    rcases o.2.2 _ _ hi hj with rfl|p|p
    · exact .inl rfl
    · exact .inr (.inl (v _ hj _ p))
    exact .inr (.inr (v _ hi _ p)))
  obtain ⟨L,h,p⟩ := V.func A V.omegaTwo (fun i => π₁ V (V.ev f i))
    (fieldDF V true ((DF.const _ f).ev (DF.input _))) (fun i hi => (place i hi).2.1)
  refine ⟨w,L,l,⟨h,?_⟩,?_⟩
  · intro i hi j hj
    rw [p i hi,p j (o.1 _ hi _ hj)]
    exact (v _ hi _ hj).2.1
  intro i hi
  rw [p _ hi]
  have low := z _ ((g _).mpr ⟨_,hi,rfl⟩)
  refine ⟨(place i hi).2.2.1,a.down low (place i hi).2.2.2,fun j hj => ?_⟩
  rw [p _ (o.1 _ hi _ hj)]
  exact a.down low (v _ hi _ hj).2.2

def Limit (V : ZFCModel.{0}) (t : V.obj) :=
  (∃ x, V.mem x t) ∧ ∀ x, V.mem x t → ∃ y, V.mem y t ∧ V.mem x y

theorem supremum (g : Rises V V.omega l) :
    ∃ z, V.mem z V.omegaTwo ∧ Limit V z ∧
      (∀ i, V.mem i V.omega → V.mem (V.ev l i) z) ∧
      ∀ x, V.mem x z → ∃ i, V.mem i V.omega ∧ V.mem x (V.ev l i) := by
  obtain ⟨Y,u,b⟩ := image_sub (F:=V.ev l) (fun j => (DF.const _ _).ev j)
    V.omega V.omegaTwo (fun _ i => ev_mem g.1 i)
  have sub : V.sub Y V.omegaTwo := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (u _).mp hy
    exact ev_mem g.1 hx
  obtain ⟨j,hj,y⟩ := regular (inf_one V) V.laws.omegaTwo_spec sub
    (IU16410.ZFCModel.trans b (sub_bound (inf_sub (inf_one V))))
  have less (i) (hi : V.mem i V.omega) : V.mem (V.ev l i) (V.sUnion Y) :=
    (V.laws.union_spec _ _).mpr ⟨_,(u _).mpr ⟨_,V.laws.infinity.1.2 _ hi,rfl⟩,
      g.2 _ (V.laws.infinity.1.2 _ hi) _ ((V.mem_succ _ _).mpr (.inr rfl))⟩
  have read (x) (hx : V.mem x (V.sUnion Y)) : ∃ i, V.mem i V.omega ∧ V.mem x (V.ev l i) := by
    obtain ⟨_,hy,t⟩ := (V.laws.union_spec _ _).mp hx
    obtain ⟨i,hi,rfl⟩ := (u _).mp hy
    exact ⟨_,hi,t⟩
  refine ⟨_,?_,⟨⟨_,less _ V.laws.infinity.1.1⟩,?_⟩,less,read⟩
  · have h := (inf_two V).1.1
    have down : V.sub (V.sUnion Y) V.omegaTwo := by
      intro x hx
      obtain ⟨_,m,r⟩ := (V.laws.union_spec _ _).mp hx
      exact h.1 _ (sub _ m) _ r
    have low : V.sub (V.sUnion Y) j := by
      intro x hx
      obtain ⟨_,m,r⟩ := (V.laws.union_spec _ _).mp hx
      exact h.2.1 _ hj _ (y _ m) _ r
    by_cases eq : V.sUnion Y = j
    · exact eq.symm ▸ hj
    obtain ⟨x,hx,nx⟩ : ∃ x, V.mem x j ∧ ¬V.mem x (V.sUnion Y) := by
      by_contra no
      exact eq (V.laws.ext _ _ fun x => ⟨low _,fun m => Classical.byContradiction
        (fun w => no ⟨x,m,w⟩)⟩)
    have init : V.isTrans (V.sUnion Y) := by
      intro a ha z hz
      obtain ⟨i,hi,m⟩ := read a ha
      exact (V.laws.union_spec _ _).mpr ⟨_,(u _).mpr ⟨_,hi,rfl⟩,h.2.1 _ (ev_mem g.1 hi) _ m _ hz⟩
    have jO := ord_mem h hj
    have o : V.Ordinal (V.sUnion Y) :=
      ⟨init,fun _ m => h.2.1 _ (down _ m),fun _ _ m n => h.2.2 _ _ (down _ m) (down _ n)⟩
    rcases ord_compare o jO with p|p
    · exact (nx (p _ hx)).elim
    exact h.1 _ hj _ p
  intro x hx
  obtain ⟨i,hi,r⟩ := read x hx
  exact ⟨_,less i hi,r⟩

end IU1636.Relative
