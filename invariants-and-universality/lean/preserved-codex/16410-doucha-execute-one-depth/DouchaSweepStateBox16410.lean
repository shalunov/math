import DouchaConcreteActions16410

/-! Model-set box of five actual graphs, and internal processed/deeper
node tests for one ranked sweep history. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
set_option maxRecDepth 15000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def PackState (M : ZFCModel.{0}) (l r p q v : M.obj) : M.obj :=
  M.ordered l (M.ordered r (M.ordered p (M.ordered q v)))

def RawPackState (M : ZFCModel.{0}) (s l r p q v : M.obj) : Prop :=
  ∃ a b c, s = M.ordered l a ∧ a = M.ordered r b ∧ b = M.ordered p c ∧ c = M.ordered q v

theorem dRawPackState (M : ZFCModel.{0}) (s l r p q v : Nat) :
    M.D (fun e => RawPackState M (e s) (e l) (e r) (e p) (e q) (e v)) := by
  unfold RawPackState
  repeat first | apply D.orderedEq | apply D.both | apply D.some

theorem raw_pack_state_iff {s l r p q v : M.obj} :
    RawPackState M s l r p q v ↔ s = PackState M l r p q v := by
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩
    exact h
  · rintro rfl
    exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩

theorem pack_state_inj {l r p q v l' r' p' q' v' : M.obj}
    (h : PackState M l r p q v = PackState M l' r' p' q' v') :
    l = l' ∧ r = r' ∧ p = p' ∧ q = q' ∧ v = v' := by
  obtain ⟨l,r'⟩ := ordered_inj h
  obtain ⟨r,p'⟩ := ordered_inj r'
  obtain ⟨p,q'⟩ := ordered_inj p'
  obtain ⟨q,v⟩ := ordered_inj q'
  exact ⟨l,r,p,q,v⟩

private theorem map_in_power {C X Y f : M.obj} (P : M.Product X Y C) (F : M.Map f X Y) :
    M.mem f (M.power C) :=
  (M.laws.power_spec _ _).mpr (fun x hx => by
    obtain ⟨v,vx,eq⟩ := F.1 x hx
    exact (P _).mpr ⟨v,_,vx,(F.2 _ vx).1,eq⟩)

/-- Actual set bounding all complete state tuples, not a meta-level
collection of possible maps. -/
theorem sweep_state_box (M : ZFCModel.{0}) (n N A B : M.obj) :
    ∃ S, ∀ l r p q v, M.Map l n A → M.Map r n A → M.Map p (M.succ n) A →
      M.Map q (M.succ n) A → M.Map v N B → M.mem (PackState M l r p q v) S := by
  obtain ⟨G,Gc⟩ := M.cartesian n A
  obtain ⟨H,Hc⟩ := M.cartesian (M.succ n) A
  obtain ⟨V,Vc⟩ := M.cartesian N B
  obtain ⟨D,Dc⟩ := M.cartesian (M.power H) (M.power V)
  obtain ⟨C,Cc⟩ := M.cartesian (M.power H) D
  obtain ⟨R,Rc⟩ := M.cartesian (M.power G) C
  obtain ⟨S,Sc⟩ := M.cartesian (M.power G) R
  refine ⟨S,?_⟩
  intro l r p q v L RR P Q J
  exact (Sc _).mpr ⟨_,_,map_in_power Gc L,(Rc _).mpr ⟨_,_,map_in_power Gc RR,
    (Cc _).mpr ⟨_,_,map_in_power Hc P,(Dc _).mpr ⟨_,_,map_in_power Hc Q,map_in_power Vc J,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def RawDone (M : ZFCModel.{0}) (plan roster val id stage : M.obj) : Prop :=
  ∀ j rank node, M.mem j stage → M.atPair plan j rank → M.atPair roster rank node → M.atPair val node id

theorem dRawDone (M : ZFCModel.{0}) (plan roster val id stage : Nat) :
    M.D (fun e => RawDone M (e plan) (e roster) (e val) (e id) (e stage)) := by
  unfold RawDone
  repeat first | apply D.atPair | apply D.atom | apply D.every | apply D.imp

theorem raw_done_iff {plan roster val id stage count len active A N B : M.obj}
    (P : M.Map plan count active) (R : M.Map roster len A) (V : M.Map val N B)
    (in' : M.sub stage count) (ar : M.sub active len) (nodes : M.sub A N) :
    RawDone M plan roster val id stage ↔
      ∀ j, M.mem j stage → M.app val (M.app roster (M.app plan j)) = id := by
  constructor
  · intro good j hj
    have jc := in' j hj
    have rl := ar _ (P.2 _ jc).1
    exact map_at V (good _ _ _ hj (P.2 _ jc).2 (R.2 _ rl).2)
  · intro done j rank node hj pa rp
    have jc := in' j hj
    have rl := ar _ (P.2 _ jc).1
    have rn := nodes _ (R.2 _ rl).1
    have atVal := done j hj ▸ (V.2 _ rn).2
    exact (map_at R rp) ▸ (map_at P pa) ▸ atVal

def RawDeeperKeeps (M : ZFCModel.{0}) (N depth level old val : M.obj) : Prop :=
  ∀ t d v, M.mem t N → M.atPair depth t d → M.mem level d → M.atPair old t v → M.atPair val t v

theorem dRawDeeperKeeps (M : ZFCModel.{0}) (N depth level old val : Nat) :
    M.D (fun e => RawDeeperKeeps M (e N) (e depth) (e level) (e old) (e val)) := by
  unfold RawDeeperKeeps
  repeat first | apply D.atPair | apply D.atom | apply D.every | apply D.imp

theorem raw_deeper_keeps_iff {N depth level old val O A B : M.obj}
    (D : M.Map depth N O) (V : M.Map old N A) (W : M.Map val N B) :
    RawDeeperKeeps M N depth level old val ↔
      ∀ t, M.mem t N → M.mem level (M.app depth t) → M.app val t = M.app old t := by
  constructor
  · intro H t tn big
    exact map_at W (H _ _ _ tn (D.2 _ tn).2 big (V.2 _ tn).2)
  · intro H t d v tn dep big hit
    have eq := H t tn ((map_at D dep).symm ▸ big)
    exact (eq.trans (map_at V hit)) ▸ (W.2 _ tn).2

end IU16410.DouchaMixed

