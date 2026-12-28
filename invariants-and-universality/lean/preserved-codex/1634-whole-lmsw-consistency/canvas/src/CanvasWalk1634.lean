import CanvasCount1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}

variable {P : Poset V} {D : V.obj → V.obj → Prop}

/-- An internally countable descending chain through an internally
definable total strengthening relation. -/
theorem walk (c : Coded V P) (f : Internal2 V D)
    (hp : P.valid p) (step : ∀ x, P.valid x → ∃ y, Refines P y x ∧ D x y) :
    ∃ A, V.AtMost A V.omega ∧ V.mem p A ∧ Descending P A ∧
      (∀ x, V.mem x A → Refines P x p) ∧ ∀ x, V.mem x A → ∃ y, V.mem y A ∧ D x y := by
  obtain ⟨B,_,b,_⟩ := id c
  obtain ⟨R,r⟩ := V.defineRel B B (fun x y => Refines P y x ∧ D x y)
    ((refinesDP c (DF.here _) (DF.here _).up).both (f (DF.here _).up (DF.here _)))
  obtain ⟨F,m,s⟩ := select r (by
    intro x hx
    obtain ⟨y,e,d⟩ := step x ((b _).mp hx)
    exact ⟨y,(b _).mpr e.1,e,d⟩)
  obtain ⟨u,h,t⟩ := V.iterate m ((b _).mpr hp)
  have start := map_at h t.1
  have next (x) (hx : V.mem x V.omega) :
      Refines P (V.app u (V.succ x)) (V.app u x) ∧ D (V.app u x) (V.app u (V.succ x)) := by
    rw [V.run_eval m h t _ hx]
    exact s _ (h.2 _ hx).1
  have down (y) (hy : V.mem y V.omega) : ∀ x, V.mem x y → Refines P (V.app u y) (V.app u x) := by
    let pred := fun i => ∀ x, V.mem x i → Refines P (V.ev u i) (V.ev u x)
    have d : DP (singleC V) pred := by
      apply DP.every
      apply DP.imp (DP.mem (DF.here _) (DF.input _).up)
      exact refinesDP c ((DF.const _ u).ev (DF.input _).up) ((DF.const _ u).ev (DF.here _))
    have e := IU16410.Construct.induct pred d V.omega_ord.1 (by
      intro i hi ih x hx
      rw [ev_map h hi,ev_map h (V.omega_ord.1 _ hi _ hx)]
      rcases V.pred _ hi with rfl|⟨j,hj,rfl⟩
      · exact (V.laws.empty_spec _ hx).elim
      rcases (V.mem_succ _ _).mp hx with v|rfl
      · have q := ih j ((V.mem_succ _ _).mpr (.inr rfl)) x v
        rw [ev_map h hj,ev_map h (V.omega_ord.1 _ hj _ v)] at q
        exact (next _ hj).1.trans q
      exact (next _ hj).1)
    intro x hx
    rw [←ev_map h hy,←ev_map h (V.omega_ord.1 _ hy _ hx)]
    exact e _ hy _ hx
  obtain ⟨A,a,l⟩ := image_sub (F:=V.ev u) (fun i => (DF.const _ u).ev i)
    V.omega B (fun _ w => ev_mem h w)
  have get {x} (hx : V.mem x V.omega) : V.mem (V.app u x) A := (a _).mpr ⟨_,hx,ev_map h hx⟩
  have back {z} (hz : V.mem z A) : ∃ x, V.mem x V.omega ∧ z = V.app u x := by
    obtain ⟨x,hx,rfl⟩ := (a _).mp hz
    exact ⟨_,hx,ev_map h hx⟩
  refine ⟨A,l,start ▸ get V.laws.infinity.1.1,?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨x,hx,rfl⟩ := back hi
    obtain ⟨y,hy,rfl⟩ := back hj
    rcases V.omega_ord.2.2 _ _ hx hy with rfl|l|l
    · exact .inl (self ((b _).mp (h.2 _ hx).1))
    · exact .inr (down _ hy _ l)
    exact .inl (down _ hx _ l)
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := back hi
    rcases V.omega_ord.2.2 _ _ hx V.laws.infinity.1.1 with eq|l|l
    · rw [eq,start]; exact self hp
    · exact (V.laws.empty_spec _ l).elim
    exact start ▸ down _ hx _ l
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := back hi
    exact ⟨_,get (V.laws.infinity.1.2 _ hx),(next _ hx).2⟩
end Canvas
end
end IU1634.Native
