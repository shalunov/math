import SharpActualEMUnboundedHistory

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {P : V.obj → V.obj → Prop}

private def emBlockEligible (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop)
    (p x y : V.obj) : Prop :=
  P p y ∧ (V.Ordinal x → V.mem x y)

private def emBlockNext (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop)
    (p x y : V.obj) : Prop :=
  emBlockEligible V P p x y ∧ ∀ z, V.mem z y → ¬ emBlockEligible V P p x z

private theorem emBlockEligibleDef (pd : ∀ a i, V.D (fun s => P (s a) (s i)))
    (p x y : Nat) : V.D (fun s => emBlockEligible V P (s p) (s x) (s y)) := by
  unfold emBlockEligible
  apply D.both (pd p y)
  unfold Sets.Ordinal Sets.isTrans Sets.sub
  int16410

private theorem emBlockNextDef (pd : ∀ a i, V.D (fun s => P (s a) (s i)))
    (p x y : Nat) : V.D (fun s => emBlockNext V P (s p) (s x) (s y)) := by
  unfold emBlockNext
  apply D.both (emBlockEligibleDef pd p x y)
  apply D.every
  exact (D.atom V 0 (y+1)).imp (emBlockEligibleDef pd (p+1) (x+1) 0).neg

/-- An ordinal input goes to the least strictly later eligible point.
For other inputs choose the least eligible point, so the operator used by
internal recursion is genuinely total. -/
private theorem emBlockNextExists (p : V.obj)
    (pd : ∀ a i, V.D (fun s => P (s a) (s i)))
    (ord : ∀ i, P p i → V.Ordinal i)
    (unb : ∀ k, V.Ordinal k → ∃ i, P p i ∧ V.mem k i) (x : V.obj) :
    ∃ y, emBlockNext V P p x y := by
  have some : ∃ b, emBlockEligible V P p x b := by
    by_cases ox : V.Ordinal x
    · obtain ⟨b,h,xb⟩ := unb x ox
      exact ⟨b,h,fun _ => xb⟩
    · obtain ⟨b,h,_⟩ := unb _ V.omega_ord
      exact ⟨b,h,fun o => (ox o).elim⟩
  obtain ⟨b,hb⟩ := some
  obtain ⟨Q,read⟩ := V.cut (V.succ b) (push p (V.env x))
    (fun s => emBlockEligible V P (s 1) (s 2) (s 0)) (emBlockEligibleDef pd 1 2 0)
  change ∀ y, V.mem y Q ↔ V.mem y (V.succ b) ∧ emBlockEligible V P p x y at read
  have bq := (read b).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),hb⟩
  obtain ⟨y,yq,least⟩ := V.laws.foundation Q (nonempty_set bq)
  obtain ⟨yb,hy⟩ := (read y).mp yq
  exact ⟨y,hy,fun z zy hz => least z zy ((read z).mpr
    ⟨(sharp_em_succ_ordinal (ord _ hb.1)).1 _ yb _ zy,hz⟩)⟩

private theorem emBlockNextUnique (p : V.obj) (ord : ∀ i, P p i → V.Ordinal i)
    (x y z : V.obj) (hy : emBlockNext V P p x y) (hz : emBlockNext V P p x z) : y = z := by
  rcases sharp_actual_em_receiver_compare (ord y hy.1.1) (ord z hz.1.1) with eq|yz|zy
  · exact eq
  · exact (hz.2 _ yz hy.1).elim
  · exact (hy.2 _ zy hz.1).elim

/-- Internal enumeration of an unbounded class, by Replacement and
Foundation on the domain of the requested length. -/
private theorem emBlockEnumerate (p : V.obj)
    (pd : ∀ a i, V.D (fun s => P (s a) (s i)))
    (ord : ∀ i, P p i → V.Ordinal i)
    (unb : ∀ k, V.Ordinal k → ∃ i, P p i ∧ V.mem k i) {d : V.obj} (od : V.Ordinal d) :
    ∃ F X, V.Map F d X ∧ (∀ i, V.mem i d → P p (V.app F i)) ∧
      ∀ i j, V.mem i d → V.mem j d → V.mem i j → V.mem (V.app F i) (V.app F j) := by
  obtain ⟨H,history⟩ := relative_history_with_parameter p (emBlockNextDef pd)
    (emBlockNextUnique p ord) (emBlockNextExists p pd ord unb) od
  exact sharp_actual_em_unbounded_read
    (fun _ _ ox step => ⟨ord _ step.1.1,step.1.2 ox,step.1.1⟩) od history

/-- Every definable unbounded class of ordinals has internal strictly
increasing blocks of all ordinal lengths above every prescribed bound. -/
theorem sharp_actual_em_unbounded_blocks
    (jd : ∃ (P : V.obj → V.obj → Prop) (p : V.obj),
      (∀ a i, V.D (fun s => P (s a) (s i))) ∧ ∀ i, J i ↔ P p i)
    (ord : ∀ i, J i → V.Ordinal i)
    (unb : ∀ k, V.Ordinal k → ∃ i, J i ∧ V.mem k i) : longBlocks V J := by
  obtain ⟨P,p,pd,read⟩ := jd
  intro d k od ok
  let Q (q i : V.obj) := ∃ u b, q = V.ordered u b ∧ P u i ∧ V.mem b i
  have qd (a i : Nat) : V.D (fun s => Q (s a) (s i)) := by
    unfold Q
    repeat first | apply pd | apply D.orderedEq | apply D.atom | apply D.both | apply D.some
  have qr (i : V.obj) : Q (V.ordered p k) i ↔ J i ∧ V.mem k i := by
    constructor
    · rintro ⟨u,b,e,h,bh⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨(read _).mpr h,bh⟩
    · exact fun h => ⟨p,k,rfl,(read _).mp h.1,h.2⟩
  have qo (i : V.obj) (iq : Q (V.ordered p k) i) := ord i ((qr _).mp iq).1
  have qu (a : V.obj) (oa : V.Ordinal a) : ∃ i, Q (V.ordered p k) i ∧ V.mem a i := by
    rcases sharp_actual_em_receiver_compare oa ok with eq|ak|ka
    · obtain ⟨i,ji,ki⟩ := unb k ok
      exact ⟨i,(qr i).mpr ⟨ji,ki⟩,eq.symm ▸ ki⟩
    · obtain ⟨i,ji,ki⟩ := unb k ok
      exact ⟨i,(qr i).mpr ⟨ji,ki⟩,(ord _ ji).1 _ ki _ ak⟩
    · obtain ⟨i,ji,ai⟩ := unb a oa
      exact ⟨i,(qr i).mpr ⟨ji,(ord _ ji).1 _ ai _ ka⟩,ai⟩
  obtain ⟨F,X,fm,qf,inc⟩ := emBlockEnumerate _ qd qo qu od
  exact ⟨F,X,fm,fun i id' => (qr _).mp (qf i id'),inc⟩

/-- Two-parameter specialization for a fixed mark and a fixed type. -/
theorem sharp_actual_em_unbounded_blocks_two (B w : V.obj)
    {P : V.obj → V.obj → V.obj → Prop}
    (pd : ∀ a b i, V.D (fun s => P (s a) (s b) (s i)))
    (eq : ∀ i, J i ↔ P B w i)
    (ord : ∀ i, J i → V.Ordinal i)
    (unb : ∀ k, V.Ordinal k → ∃ i, J i ∧ V.mem k i) : longBlocks V J := by
  let Q (q i : V.obj) := ∃ a b, q = V.ordered a b ∧ P a b i
  refine sharp_actual_em_unbounded_blocks ⟨Q,V.ordered B w,?_,?_⟩ ord unb
  · intro a i
    unfold Q
    repeat first | apply pd | apply D.orderedEq | apply D.both | apply D.some
  · intro i
    constructor
    · exact fun h => ⟨B,w,rfl,(eq _).mp h⟩
    · rintro ⟨a,b,e,h⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact (eq _).mpr h

end IU13B2.Dyadic.InternalTree.Loom
