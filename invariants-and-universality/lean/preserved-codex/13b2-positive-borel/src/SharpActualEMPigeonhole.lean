import SharpActualEMReceiverGround
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Relocate both free arguments and the complete parameter environment.
No assumption about the number of parameters is needed. -/
private theorem emHoleRename (V : ZFCModel.{0}) (φ : Formula) (σ i offset : Nat) :
    V.D (fun s => φ.holds V.mem
      (push (s i) (push (s σ) (fun n => s (n + offset))))) := by
  let r := push i (push σ (fun n => n + offset))
  refine ⟨sharpRename r φ,fun s => (sharp_rename V.mem φ r s).trans ?_⟩
  have eq : s ∘ r = push (s i) (push (s σ) (fun n => s (n + offset))) := by
    funext n
    rcases n with _|_|n <;> rfl
  rw [eq]

private def emHole (V : ZFCModel.{0}) (φ : Formula) (s : Nat → V.obj) (σ a : V.obj) : Prop :=
  V.Ordinal a ∧ ¬∃ j, φ.holds V.mem (push j (push σ s)) ∧ V.mem a j

private theorem emHoleDef (V : ZFCModel.{0}) (φ : Formula) (σ a offset : Nat) :
    V.D (fun s => emHole V φ (fun n => s (n + offset)) (s σ) (s a)) := by
  unfold emHole
  apply D.both
  · unfold Sets.Ordinal Sets.isTrans
    int16410
  apply D.neg
  apply D.some
  exact (emHoleRename V φ (σ+1) 0 (offset+1)).both (D.atom V (a+1) 0)

private def emFirstHole (V : ZFCModel.{0}) (φ : Formula) (s : Nat → V.obj) (σ a : V.obj) : Prop :=
  emHole V φ s σ a ∧ ∀ b, V.mem b a → ¬emHole V φ s σ b

private theorem emFirstHoleDef (V : ZFCModel.{0}) (φ : Formula) :
    V.D (fun s => emFirstHole V φ (fun n => s (n+2)) (s 1) (s 0)) := by
  unfold emFirstHole
  apply D.both (emHoleDef V φ 1 0 2)
  apply D.every
  exact (D.atom V 0 1).imp (emHoleDef V φ 2 0 3).neg

private theorem emFirstHoleExists (φ : Formula) (s : Nat → V.obj) (σ : V.obj)
    (h : ∃ a, emHole V φ s σ a) :
    ∃ a, emFirstHole V φ s σ a ∧ ∀ b, emFirstHole V φ s σ b → b = a := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨T,r⟩ := V.cut (V.succ a) (push σ s)
    (fun t => emHole V φ (fun n => t (n+2)) (t 1) (t 0)) (emHoleDef V φ 1 0 2)
  change ∀ b, V.mem b T ↔ V.mem b (V.succ a) ∧ emHole V φ s σ b at r
  have at' := (r _).mpr ⟨(V.mem_succ a a).mpr (.inr rfl),ha⟩
  obtain ⟨m,mt,first⟩ := V.laws.foundation T (nonempty_set at')
  obtain ⟨ma,hm⟩ := (r m).mp mt
  have least (b : V.obj) (bm : V.mem b m) : ¬ emHole V φ s σ b :=
    fun hb => first _ bm ((r b).mpr ⟨(sharp_em_succ_ordinal ha.1).1 _ ma _ bm,hb⟩)
  refine ⟨m,⟨hm,least⟩,fun b hb => ?_⟩
  rcases sharp_actual_em_receiver_compare hb.1.1 hm.1 with eq|bm|mb
  · exact eq
  · exact (least _ bm hb.1).elim
  · exact (hb.2 _ mb hm).elim

/-- Separate only the colors missing some ordinal. Replacement then
takes their unique first omissions, without a default color or index. -/
private theorem emHoleRange (D : V.obj) (φ : Formula) (s : Nat → V.obj) :
    ∃ Y, ∀ m, V.mem m Y ↔ ∃ σ, V.mem σ D ∧ emFirstHole V φ s σ m := by
  obtain ⟨C,c⟩ := V.cut D s
    (fun t => ∃ a, emHole V φ (fun n => t (n+1)) (t 0) a)
    (by apply ZFCModel.D.some; exact emHoleDef V φ 1 0 2)
  change ∀ σ, V.mem σ C ↔ V.mem σ D ∧ ∃ a, emHole V φ s σ a at c
  obtain ⟨ψ,p⟩ := emFirstHoleDef V φ
  have spec (σ a : V.obj) :
      ψ.holds V.mem (push a (push σ s)) ↔ emFirstHole V φ s σ a :=
    p (push a (push σ s))
  obtain ⟨Y,y⟩ := V.laws.replacement ψ s C (fun σ h => by
    obtain ⟨m,hm,unique⟩ := emFirstHoleExists φ s σ ((c σ).mp h).2
    exact ⟨m,(spec _ _).mpr hm,fun b hb => unique b ((spec _ _).mp hb)⟩)
  refine ⟨Y,fun m => (y m).trans ?_⟩
  constructor
  · rintro ⟨σ,hc,hm⟩
    exact ⟨σ,((c σ).mp hc).1,(spec σ m).mp hm⟩
  · rintro ⟨σ,hd,hm⟩
    exact ⟨σ,(c σ).mpr ⟨hd,m,hm.1⟩,(spec σ m).mpr hm⟩

private theorem emHoleSup {Y : V.obj} (ord : ∀ a, V.mem a Y → V.Ordinal a) :
    V.Ordinal (V.sUnion Y) ∧
      ∀ a, V.mem a Y → a = V.sUnion Y ∨ V.mem a (V.sUnion Y) := by
  have member (x : V.obj) (hx : V.mem x (V.sUnion Y)) : V.Ordinal x := by
    obtain ⟨a,ay,xa⟩ := (V.laws.union_spec _ _).mp hx
    exact ord_mem (ord _ ay) xa
  have o : V.Ordinal (V.sUnion Y) := by
    refine ⟨?_,fun x hx => (member x hx).1,fun x y hx hy =>
      sharp_actual_em_receiver_compare (member _ hx) (member _ hy)⟩
    intro x hx y yx
    obtain ⟨a,ay,xa⟩ := (V.laws.union_spec _ _).mp hx
    exact (V.laws.union_spec _ _).mpr ⟨a,ay,(ord _ ay).1 _ xa _ yx⟩
  refine ⟨o,fun a ha => sharp_em_transitive_subordinal (ord _ ha).1 o ?_⟩
  exact fun x hx => (V.laws.union_spec _ _).mpr ⟨a,ha,hx⟩

/-- One internal bound works simultaneously for every color in the set D.
A color realized at an ordinal above that bound must hit every ordinal.
The predicate may use arbitrary fixed first-order parameters. -/
theorem sharp_actual_em_pigeonhole_bound (D : V.obj) {P : V.obj → V.obj → Prop}
    (pd : ∃ (φ : Formula) (s : Nat → V.obj),
      ∀ σ i, φ.holds V.mem (push i (push σ s)) ↔ P σ i) :
    ∃ k, V.Ordinal k ∧ ∀ σ i, V.mem σ D → P σ i → V.Ordinal i → V.mem k i →
      ∀ a, V.Ordinal a → ∃ j, P σ j ∧ V.mem a j := by
  obtain ⟨φ,s,defP⟩ := pd
  obtain ⟨Y,read⟩ := emHoleRange D φ s
  have ord (m : V.obj) (my : V.mem m Y) : V.Ordinal m := by
    obtain ⟨_,_,first⟩ := (read m).mp my
    exact first.1.1
  obtain ⟨ok,bound⟩ := emHoleSup ord
  refine ⟨V.sUnion Y,ok,?_⟩
  intro σ i sd pi oi ki a oa
  apply Classical.byContradiction
  intro none
  have miss : emHole V φ s σ a := by
    refine ⟨oa,?_⟩
    rintro ⟨j,pj,aj⟩
    exact none ⟨j,(defP _ _).mp pj,aj⟩
  obtain ⟨m,first,_⟩ := emFirstHoleExists φ s σ ⟨a,miss⟩
  have my := (read _).mpr ⟨σ,sd,first⟩
  have mi : V.mem m i := (bound m my).elim (fun eq => eq.symm ▸ ki) (oi.1 _ ki _)
  exact first.1.2 ⟨i,(defP σ i).mpr pi,mi⟩

end IU13B2.Dyadic.InternalTree.Loom
