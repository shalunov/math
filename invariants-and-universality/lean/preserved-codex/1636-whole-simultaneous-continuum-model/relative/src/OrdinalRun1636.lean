import PaletteBits1634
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

/-- The selected values at all preceding stages form an internal set. -/
def past (V : ZFCModel.{0}) (X S i : V.obj) :=
  collect V (fun x => V.mem x X ∧ ∃ j, V.mem j i ∧ V.atPair S j x)

theorem past_iff (V : ZFCModel.{0}) (X S i x : V.obj) :
    V.mem x (past V X S i) ↔ V.mem x X ∧ ∃ j, V.mem j i ∧ V.atPair S j x :=
  collect_iff (V.defineSet X (fun x => ∃ j, V.mem j i ∧ V.atPair S j x) (by cells1634)) x

theorem pastDF {W : Type} {C : V.Ctx W} {s i : W → V.obj}
    (X : V.obj) (u : DF C s) (w : DF C i) : DF C (fun z => past V X (s z) (i z)) :=
  collect_df (fun z x => V.mem x X ∧ ∃ j, V.mem j (i z) ∧ V.atPair (s z) j x)
    ((DP.mem (DF.here _) (DF.const _ X)).both
      (DP.some ((DP.mem (DF.here _) w.up.up).both
        (DP.atPair u.up.up (DF.here _) (DF.here _).up))))
    (fun _ => ⟨_,past_iff _ _ _ _⟩)

theorem schedule (a : V.Ordinal A) (m : V.Map f (V.power X) X) :
    ∃ L, V.Map L A X ∧ ∀ i, V.mem i A → V.ev L i = V.app f (past V X L i) := by
  let rule := fun S i x => x = V.ev f (past V X S i)
  have d : Internal3 V rule := fun s i x => DP.eq x ((DF.const _ _).ev (pastDF X s i))
  obtain ⟨S,e⟩ := recurse a X d (by
    intro U W i _ b x _
    have eq : past V X U i = past V X W i := by
      apply V.laws.ext
      intro y
      rw [past_iff,past_iff]
      exact ⟨fun ⟨h,j,hj,v⟩ => ⟨h,j,hj,(b j hj _ h).mp v⟩,
        fun ⟨h,j,hj,v⟩ => ⟨h,j,hj,(b j hj _ h).mpr v⟩⟩
    unfold rule
    rw [eq])
  have sub (i) : V.mem (past V X S i) (V.power X) :=
    (V.laws.power_spec _ _).mpr (fun _ h => ((past_iff _ _ _ _ _).mp h).1)
  obtain ⟨L,l,t⟩ := V.func A X (fun i => V.ev f (past V X S i))
    ((DF.const _ _).ev (pastDF X (DF.const _ S) (DF.input _))) (fun i _ => ev_mem m (sub i))
  refine ⟨L,l,fun i hi => ?_⟩
  have eq : past V X L i = past V X S i := by
    apply V.laws.ext
    intro y
    rw [past_iff,past_iff]
    have q (h : V.mem y X) (j) (hj : V.mem j i) : V.atPair L j y ↔ V.atPair S j y := by
      have hj' := a.1 _ hi _ hj
      rw [e j hj' _ h]
      unfold rule
      rw [← t j hj',ev_map l hj']
      exact ⟨fun b => (map_at l b).symm,fun b => b.symm ▸ (l.2 _ hj').2⟩
    exact ⟨fun ⟨h,j,hj,v⟩ => ⟨h,j,hj,(q h j hj).mp v⟩,
      fun ⟨h,j,hj,v⟩ => ⟨h,j,hj,(q h j hj).mpr v⟩⟩
  rw [t _ hi,eq,ev_map m (sub i)]

end IU1636.Relative
